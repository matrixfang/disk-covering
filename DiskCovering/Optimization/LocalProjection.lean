import Mathlib.Data.List.Sort
import DiskCovering.Optimization.AngleGrid

namespace DiskCover.LocalProjection
open Plantri Plantri.Grid
structure Term where
  id : ℕ
  x : ℤ
  y : ℤ

noncomputable def value (p : ℕ → P) (t : Term) : ℝ :=
  t.x * (p t.id).1 + t.y * (p t.id).2

def zero (t : Term) : Bool := intEqBool t.x 0 && intEqBool t.y 0

-- After sorting by incidence, only the current site's two sums are live.
def scan (a : Term) : List Term → Bool
  | [] => zero a
  | t::ts => if Nat.beq a.id t.id then scan ⟨a.id,a.x+t.x,a.y+t.y⟩ ts
             else zero a && scan t ts

theorem scan_ok (p : ℕ → P) (a : Term) (ts : List Term) (h : scan a ts = true) :
    value p a + (ts.map (value p)).sum = 0 := by
  induction ts generalizing a with
  | nil =>
    simp [zero, scan, intEqBool_iff] at h
    simp [value, h.1, h.2]
  | cons t ts ih =>
    rw [scan] at h
    rw [List.map_cons, List.sum_cons]
    split at h
    · rename_i e
      rw [Nat.beq_eq] at e
      have k := ih _ h
      simp only [value, Int.cast_add, e] at k ⊢
      linarith
    rw [Bool.and_eq_true] at h
    obtain ⟨l, r⟩ := h
    rw [ih _ r]
    simp [zero, intEqBool_iff] at l
    simp [value, l.1, l.2]

def deposit (t : Term) : List Term → List Term
  | [] => [t]
  | a::xs => if Nat.beq t.id a.id then
      let b : Term := ⟨a.id,t.x+a.x,t.y+a.y⟩
      if zero b then xs else b::xs
    else if Nat.ble t.id a.id then t::a::xs else a::deposit t xs

noncomputable def total (p : ℕ → P) (ts : List Term) := (ts.map (value p)).sum

theorem deposit_sum (p : ℕ → P) (t : Term) (xs : List Term) :
    total p (deposit t xs) = value p t + total p xs := by
  unfold total
  induction xs with
  | nil => simp [deposit]
  | cons a xs ih =>
    rw [deposit]
    split
    · rename_i e
      rw [Nat.beq_eq] at e
      dsimp only
      split
      · rename_i h
        simp [zero, intEqBool_iff] at h
        simp [value, e]
        have hx := congrArg (Int.cast (R:=ℝ)) h.1
        have hy := congrArg (Int.cast (R:=ℝ)) h.2
        simp at hx hy
        rw [eq_neg_of_add_eq_zero_left hx, eq_neg_of_add_eq_zero_left hy]
        ring
      · simp [value, e]; ring
    · split
      · simp
      · simp only [List.map_cons, List.sum_cons, ih]; ring

def balanced (ts : List Term) := (ts.foldr deposit []).isEmpty

theorem balanced_ok (p : ℕ → P) {ts : List Term} (h : balanced ts) :
    (ts.map (value p)).sum = 0 := by
  have aux (xs : List Term) : total p (xs.foldr deposit []) = total p xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.foldr,deposit_sum,ih]; simp [total]
  have e := aux ts
  simp [balanced] at h
  rw [h] at e
  exact e.symm

inductive Row
  | rod (i j : ℕ) (x y cost : ℤ)
  | arc (i : ℕ) (lo hi x y gain : ℤ)

def Row.terms : Row → List Term
  | .rod i j x y _ => [⟨i,x,y⟩,⟨j,-x,-y⟩]
  | .arc i _ _ x y _ => [⟨i,-x,-y⟩]

def Row.price : Row → ℤ
  | .rod _ _ _ _ c => c
  | .arc _ _ _ _ _ g => -g

def Row.checkFast (a2 b2 : ℤ) : Row → Bool
  | .rod _ _ x y c =>
    intLeBool 0 c && intLeBool (a2 * (x * x + y * y)) (b2 * (c * c))
  | .arc _ l h x y k =>
    (intLtBool (l + h) 5000000 && intLeBool 0 k && endOKBool (-l) x y k && endOKBool h x y k) ||
    (intLeBool k 0 && intLeBool (x * x + y * y) (k * k))

def Row.check (a b : ℕ) (r : Row) : Bool :=
  let az : ℤ := a
  let bz : ℤ := b
  Row.checkFast (az * az) (bz * bz) r

-- Node indices are local to the certificate. Assigning two indices the
-- same site is allowed. All angles use one common coordinate frame.
def Row.holds (p : ℕ → P) (s : ℝ) : Row → Prop
  | .rod i j _ _ _ => d (p i) (p j) ≤ s
  | .arc i l h _ _ _ => ∃ t : ℝ, p i = Plantri.pt t ∧ B t 0 l ∧ B 0 t h

theorem row_ok {p : ℕ → P} {s : ℝ} {a b : ℕ} (pos : 0 < b)
    (small : s ≤ ((a:ℝ)/b)^2) (r : Row) (h : r.check a b) (m : r.holds p s) :
    (r.terms.map (value p)).sum ≤ (r.price:ℝ) := by
  cases r with
  | rod i j x y c =>
    simp only [Row.check, Row.checkFast, Bool.and_eq_true, intLeBool_iff, ← pow_two] at h
    have e : (a:ℝ)^2*((x:ℝ)^2+(y:ℝ)^2) ≤ (b:ℝ)^2*(c:ℝ)^2 := by exact_mod_cast h.2
    have k := Cuts.projection (v:=((x:ℝ),y)) (cost:=c)
      (le_trans (show d (p i) (p j) ≤ s from m) small) (by exact_mod_cast h.1)
      (by rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (b:ℝ)^2)]
          unfold sq; linarith)
    simpa [Row.terms,value,Row.price,dot,sub_eq_add_neg,neg_add,add_comm] using k
  | arc i l hi x y k =>
    simp only [Row.check, Row.checkFast, Bool.or_eq_true, Bool.and_eq_true,
      intLtBool_iff, intLeBool_iff, endOKBool_iff, ← pow_two, and_assoc] at h
    obtain ⟨t,e,u,v⟩ := m
    have w : (k:ℝ) ≤ dot ((x:ℝ),y) (Plantri.pt t) := by
      rcases h with h|⟨neg,cost⟩
      · simpa [dot] using support x y k u v h
      have k0 : (k:ℝ) ≤ 0 := by exact_mod_cast neg
      have b : d (0,0) (Plantri.pt t) ≤ 1 := by
        simp [d,Plantri.pt,Real.cos_sq_add_sin_sq]
      have g := Cuts.projection (v:=((x:ℝ),y)) b (neg_nonneg.mpr k0) (by
        rw [one_mul,neg_sq]; simp only [sq]; exact_mod_cast cost)
      simpa [dot] using g
    simpa [dot,Row.terms,Row.price,value,e,neg_add,add_comm] using w

def sumPrices : List Row → ℤ → ℤ
  | [], acc => acc
  | r :: rs, acc => sumPrices rs (acc + r.price)

theorem sumPrices_eq (rs : List Row) (acc : ℤ) :
    sumPrices rs acc = acc + (rs.map Row.price).sum := by
  induction rs generalizing acc with
  | nil => simp [sumPrices]
  | cons r rs ih =>
    simp only [sumPrices, List.map_cons, List.sum_cons, ih]
    ring

def check (a b : ℕ) (rs : List Row) : Bool :=
  let az : ℤ := a
  let bz : ℤ := b
  !Nat.beq b 0 && rs.all (Row.checkFast (az * az) (bz * bz)) &&
    balanced (rs.flatMap Row.terms) && intLtBool (sumPrices rs 0) 0

theorem reject {a b : ℕ} {rs : List Row} (valid : check a b rs = true)
    {s : ℝ} (small : s ≤ ((a:ℝ)/b)^2) (p : ℕ → P) (hit : ∀ r ∈ rs, Row.holds p s r) : False := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    intLtBool_iff, sumPrices_eq, zero_add] at valid
  obtain ⟨⟨⟨bne, ok⟩, bal⟩, neg⟩ := valid
  have pos : 0 < b := Nat.pos_of_ne_zero fun h => by simp [h] at bne
  have sum (xs : List Row) (sub : xs ⊆ rs) :
      ((xs.flatMap Row.terms).map (value p)).sum ≤ ((xs.map Row.price).sum:ℤ) := by
    induction xs with
    | nil => simp
    | cons r xs ih =>
      have h := sub (List.mem_cons_self (a:=r) (l:=xs))
      have k := add_le_add (row_ok pos small r (ok r h) (hit r h))
        (ih (fun _ m => sub (List.mem_cons_of_mem _ m)))
      simpa using k
  have f := sum rs (by exact fun _ h => h)
  rw [balanced_ok p bal] at f
  exact neg.not_ge (by exact_mod_cast f)

theorem batch {a b : ℕ} {db : List (List Row)} (ok : db.all (check a b) = true)
    {s : ℝ} (small : s ≤ ((a:ℝ)/b)^2) {rs : List Row} (m : rs ∈ db) (p : ℕ → P)
    (hit : ∀ r ∈ rs, Row.holds p s r) : False :=
  reject (List.all_eq_true.mp ok _ m) small p hit

def Row.inflate (b : ℤ) : Row → Row
  | .rod i j x y c => .rod i j (b * x) (b * y) c
  | .arc i l h x y k => .arc i l h (b * x) (b * y) k

def Row.checkUninflated (a2 b b2 : ℤ) : Row → Bool
  | .rod _ _ x y c =>
    intLeBool 0 c && intLeBool (a2 * (x * x + y * y)) (c * c)
  | .arc _ l h x y k =>
    (intLtBool (l + h) 5000000 && intLeBool 0 k &&
      endOKScaledBool b (-l) x y k && endOKScaledBool b h x y k) ||
    (intLeBool k 0 && intLeBool (b2 * (x * x + y * y)) (k * k))

def checkUninflated (a b : ℕ) (rs : List Row) : Bool :=
  let az : ℤ := a
  let bz : ℤ := b
  !Nat.beq b 0 && rs.all (Row.checkUninflated (az * az) bz (bz * bz)) &&
    balanced (rs.flatMap Row.terms) && intLtBool (sumPrices rs 0) 0

private theorem row_uninflated_ok {p : ℕ → P} {s : ℝ} {a b : ℕ} (pos : 0 < b)
    (small : s ≤ ((a : ℝ) / b) ^ 2) (r : Row)
    (h : r.checkUninflated ((a : ℤ) * a) (b : ℤ) ((b : ℤ) * b) = true)
    (m : r.holds p s) :
    (b : ℝ) * (r.terms.map (value p)).sum ≤ (r.price : ℝ) := by
  have hck : (r.inflate (b : ℤ)).check a b = true := by
    cases r with
    | rod i j x y c =>
      simp only [Row.checkUninflated, Row.inflate, Row.check, Row.checkFast,
        Bool.and_eq_true, intLeBool_iff] at h ⊢
      refine ⟨h.1, ?_⟩
      have hb2 : (0 : ℤ) ≤ (b : ℤ) * b := mul_self_nonneg _
      have hm := mul_le_mul_of_nonneg_left h.2 hb2
      linarith [show ((a : ℤ) * a) * (((b : ℤ) * x) * ((b : ℤ) * x) + ((b : ℤ) * y) * ((b : ℤ) * y)) =
        ((b : ℤ) * b) * (((a : ℤ) * a) * (x * x + y * y)) by ring]
    | arc i l hi x y k =>
      simp only [Row.checkUninflated, Row.inflate, Row.check, Row.checkFast,
        Bool.or_eq_true, Bool.and_eq_true, intLtBool_iff, intLeBool_iff,
        endOKScaledBool_iff (Nat.cast_nonneg b), endOKBool_iff] at h ⊢
      rcases h with h1 | ⟨hk, hn⟩
      · exact .inl h1
      · refine .inr ⟨hk, ?_⟩
        linarith [show ((b : ℤ) * x) * ((b : ℤ) * x) + ((b : ℤ) * y) * ((b : ℤ) * y) =
          ((b : ℤ) * b) * (x * x + y * y) by ring]
  have hm' : (r.inflate (b : ℤ)).holds p s := by
    cases r <;> simpa [Row.inflate, Row.holds] using m
  have hok := row_ok pos small (r.inflate (b : ℤ)) hck hm'
  have hsum : ((r.inflate (b : ℤ)).terms.map (value p)).sum =
      (b : ℝ) * (r.terms.map (value p)).sum := by
    cases r <;> simp [Row.inflate, Row.terms, value] <;> ring
  have hpr : (r.inflate (b : ℤ)).price = r.price := by cases r <;> rfl
  rwa [hsum, hpr] at hok

theorem reject_uninflated {a b : ℕ} {rs : List Row} (valid : checkUninflated a b rs = true)
    {s : ℝ} (small : s ≤ ((a : ℝ) / b) ^ 2) (p : ℕ → P)
    (hit : ∀ r ∈ rs, Row.holds p s r) : False := by
  simp only [checkUninflated, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    intLtBool_iff, sumPrices_eq, zero_add] at valid
  obtain ⟨⟨⟨bne, ok⟩, bal⟩, neg⟩ := valid
  have pos : 0 < b := Nat.pos_of_ne_zero fun h => by simp [h] at bne
  have sum (xs : List Row) (sub : xs ⊆ rs) :
      (b : ℝ) * ((xs.flatMap Row.terms).map (value p)).sum ≤ ((xs.map Row.price).sum : ℤ) := by
    induction xs with
    | nil => simp
    | cons r xs ih =>
      have h := sub (List.mem_cons_self (a := r) (l := xs))
      have k := add_le_add (row_uninflated_ok pos small r (ok r h) (hit r h))
        (ih (fun _ m => sub (List.mem_cons_of_mem _ m)))
      simpa [mul_add] using k
  have f := sum rs (fun _ h => h)
  rw [balanced_ok p bal, mul_zero] at f
  exact neg.not_ge (by exact_mod_cast f)

end DiskCover.LocalProjection
