import Mathlib.Data.List.Sort
import DiskCovering.N11.Classification.Grid

namespace DiskCover.LocalProjection
open Plantri Plantri.Grid
structure Term where
  id : ℕ
  x : ℤ
  y : ℤ

noncomputable def value (p : ℕ → P) (t : Term) : ℝ :=
  t.x * (p t.id).1 + t.y * (p t.id).2

def zero (t : Term) : Bool := t.x == 0 && t.y == 0

-- After sorting by incidence, only the current site's two sums are live.
def scan (a : Term) : List Term → Bool
  | [] => zero a
  | t::ts => if a.id=t.id then scan ⟨a.id,a.x+t.x,a.y+t.y⟩ ts
             else zero a && scan t ts

theorem scan_ok (p : ℕ → P) (a : Term) (ts : List Term) (h : scan a ts = true) :
    value p a + (ts.map (value p)).sum = 0 := by
  induction ts generalizing a with
  | nil => simp [zero,scan] at h; simp [value,h.1,h.2]
  | cons t ts ih =>
    rw [scan] at h
    rw [List.map_cons,List.sum_cons]
    split at h
    · rename_i e
      have k := ih _ h
      simp only [value,Int.cast_add,e] at k ⊢
      linarith
    rw [Bool.and_eq_true] at h
    obtain ⟨l,r⟩ := h
    rw [ih _ r]
    simp [zero] at l
    simp [value,l.1,l.2]

def deposit (t : Term) : List Term → List Term
  | [] => [t]
  | a::xs => if t.id = a.id then
      let b : Term := ⟨a.id,t.x+a.x,t.y+a.y⟩
      if zero b then xs else b::xs
    else if t.id < a.id then t::a::xs else a::deposit t xs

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
      dsimp only
      split
      · rename_i h
        simp [zero] at h
        simp [value,e]
        have hx := congrArg (Int.cast (R:=ℝ)) h.1
        have hy := congrArg (Int.cast (R:=ℝ)) h.2
        simp at hx hy
        rw [eq_neg_of_add_eq_zero_left hx,eq_neg_of_add_eq_zero_left hy]
        ring
      · simp [value,e]; ring
    · split
      · simp
      · simp only [List.map_cons,List.sum_cons,ih]; ring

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

def Row.check (a b : ℕ) : Row → Bool
  | .rod _ _ x y c => decide (0 ≤ c ∧ (a:ℤ)^2*(x^2+y^2) ≤ (b:ℤ)^2*c^2)
  | .arc _ l h x y k => decide ((l+h < 5000000 ∧ 0 ≤ k ∧ EndOK (-l) x y k ∧ EndOK h x y k) ∨
      (k ≤ 0 ∧ x^2+y^2 ≤ k^2))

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
    rw [Row.check,decide_eq_true_eq] at h
    have e : (a:ℝ)^2*((x:ℝ)^2+(y:ℝ)^2) ≤ (b:ℝ)^2*(c:ℝ)^2 := by exact_mod_cast h.2
    have k := Cuts.projection (v:=((x:ℝ),y)) (cost:=c)
      (le_trans (show d (p i) (p j) ≤ s from m) small) (by exact_mod_cast h.1)
      (by rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (b:ℝ)^2)]
          unfold sq; linarith)
    simpa [Row.terms,value,Row.price,dot,sub_eq_add_neg,neg_add,add_comm] using k
  | arc i l hi x y k =>
    rw [Row.check,decide_eq_true_eq] at h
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

def check (a b : ℕ) (rs : List Row) :=
  decide (0 < b) && rs.all (Row.check a b) && balanced (rs.flatMap Row.terms) &&
    decide ((rs.map Row.price).sum < 0)

theorem reject {a b : ℕ} {rs : List Row} (valid : check a b rs = true)
    {s : ℝ} (small : s ≤ ((a:ℝ)/b)^2) (p : ℕ → P) (hit : ∀ r ∈ rs, Row.holds p s r) : False := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at valid
  obtain ⟨⟨⟨pos,ok⟩,bal⟩,neg⟩ := valid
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

#print axioms batch
#print axioms reject
end DiskCover.LocalProjection
