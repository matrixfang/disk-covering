import DiskCovering.N21.Classification.FastSpan
import DiskCovering.N21.Classification.NonCrossing
import DiskCovering.N21.Classification.OrbitBan
import DiskCovering.N21.Classification.Radial21

namespace DiskCover.Frontier
open Finset Plantri Plantri.FixedRim TwentyOne
variable {n B : ℕ} {g h : Mesh n} {i j k l x y : Fin n} {L : List (Face n)}
variable {σ τ : Equiv.Perm (Fin n)}

theorem linked_of_edge (ne : i ≠ j) (e : edge h i j) : linkedSide h.f i j := by
  obtain ⟨⟨a,b,c⟩,m,p,q⟩ := e
  refine ⟨_,m,?_⟩
  simp [sideOf] at p q ⊢
  rcases p with rfl|rfl|rfl <;> rcases q with rfl|rfl|rfl <;> simp_all

def route (B : ℕ) (L : List (Face n)) (i x k : Fin n) (a b : ℕ) :=
  if x=i then linkAt L a i k else decide (B ≤ x.val) && linkAt L a i x && linkAt L b x k

theorem route_ok {a b} (ok : ∀ f ∈ L.toFinset, seen h σ f)
    (fixed : ∀ v : Fin n, v.val < B → σ v=v)
    (ik : i.val < k.val) (kb : k.val < B)
    (p : route B L i x k a b) : path2 B h.f i (σ x) k := by
  have hi := fixed i (ik.trans kb)
  have hk := fixed k kb
  unfold route at p
  split at p
  · rename_i e
    have q := edge_at ok p
    rw [hi,hk] at q
    exact .inl ⟨e ▸ hi,linked_of_edge (by omega) q⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq] at p
  obtain ⟨⟨s,e⟩,f⟩ := p
  have sx : B ≤ (σ x).val := by
    by_contra! u
    have := σ.injective (fixed _ u)
    omega
  have q := edge_at ok e
  have r := edge_at ok f
  rw [hi] at q
  rw [hk] at r
  exact .inr ⟨sx,linked_of_edge (by omega) q,linked_of_edge (by omega) r⟩

def crosses (B : ℕ) (L : List (Face n)) (i j k l x y : Fin n) (a b c d : ℕ) :=
  decide (i.val < j.val ∧ j.val < k.val ∧ k.val < l.val ∧ l.val < B ∧ x ≠ y) &&
  route B L i x k a b && route B L j y l c d

theorem crosses_ok {a b c d} (disk : Disk g) (iso : Relabel g h τ)
    (rim : h.b=(cycle n B).toFinset) (p : crosses B L i j k l x y a b c d) :
    ¬ embeds h (cycle n B) L.toFinset := by
  rintro ⟨σ,r,ok⟩
  have fix (v : Fin n) (hv : v.val < B) : σ v=v := by
    have m : (v,if u : v.val+1 < B ∧ v.val+1 < n then ⟨v.val+1,u.2⟩ else ⟨0,by omega⟩) ∈
        cycle n B := by
      unfold cycle
      exact List.mem_filterMap.mpr ⟨v.val,List.mem_range.mpr hv,by rw [dite_eq_left v.isLt]⟩
    exact (r _ m).1
  simp only [crosses,Bool.and_eq_true,decide_eq_true_eq] at p
  obtain ⟨⟨⟨ij,jk,kl,lb,ne⟩,f⟩,t⟩ := p
  have q := planar_ok disk iso rim h.f (Subset.refl _)
  rw [planar,decide_eq_true_eq] at q
  exact ne (σ.injective (q i j k l ij jk kl lb _ _
    (route_ok ok fix (ij.trans jk) (kl.trans lb) f)
    (route_ok ok fix (jk.trans kl) lb t)))

end DiskCover.Frontier

namespace DiskCover.Frontier
open Finset Plantri Plantri.FixedRim TwentyOne Real
variable {n : ℕ} {R : List (Pair n)} {g : Mesh n} {L : List (Face n)}
variable {u : ℕ → Fin n} {θ : ℕ → ℝ} {z : Layout n} {s : ℝ}

inductive LocalCut (n : ℕ) where
  | wings (i j k x y : Fin n) (a b c d : ℕ)
  | four (shift : Fin 14) (rev : Bool) (x : Fin n) (a b c d : ℕ)

def localTest (L : List (Face n)) : LocalCut n → Bool
  | .wings i j k x y a b c d =>
    decide (i.val < 14 ∧ j.val=(i.val+4)%14 ∧ k.val=(i.val+8)%14) &&
      linkAt L a i x && linkAt L b j x && linkAt L c k y && linkAt L d j y
  | .four shift rev x a b c d =>
    if h : 14 ≤ n then
      let f := fun i => (⟨slot shift rev i,Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0<14)) h⟩ : Fin n)
      linkAt L a (f 3) x && linkAt L b (f 6) x && linkAt L c (f 10) (f 12) &&
        linkAt L d (f 0) (f 12)
    else false

theorem local_ok (seq : Aligned R u) (w : Witness g z s) (lt : s < limit)
    (arcs : Arcs z s 14 u θ) (lap : θ 14=θ 0+2*π) {cut : LocalCut n}
    (h : localTest L cut) : ¬ embeds g R L.toFinset := by
  rintro ⟨σ,rim,ok⟩
  have fix (i : Fin n) (hi : i.val < 14) : σ i=i :=
    (fixed_owner seq rim hi).trans (Fin.ext (seq _ hi).1)
  have owner := fun i hi => (seq i hi).1
  cases cut with
  | wings i j k x y a b c d =>
    simp only [localTest,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hi,hj,hk⟩,e⟩,f⟩,q⟩,r⟩ := h
    have P := wings_ok w lt arcs lap owner g.f (Subset.refl _)
    rw [twoWings,decide_eq_true_eq] at P
    have common' {i j x : Fin n} {a b} (p : i.val < 14) (t : j.val < 14)
        (m : linkAt L a i x) (l : linkAt L b j x) : common g.f i j = true := by
      have E := edge_at ok m
      have F := edge_at ok l
      rw [fix i p] at E
      rw [fix j t] at F
      exact decide_eq_true ⟨σ x,E,F⟩
    exact P rfl i j k hi hj hk (common' hi (by omega) e f)
      (common' (by omega) (by omega) q r)
  | four shift rev x a b c d =>
    rw [localTest] at h
    split at h
    · rename_i hn
      let f := fun i => (⟨slot shift rev i,Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0<14)) hn⟩ : Fin n)
      have eq (i) : σ (f i)=u (slot shift rev i) :=
        fixed_owner seq rim (i:=f i) (Nat.mod_lt _ (by decide))
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨e,b'⟩,c'⟩,d'⟩ := h
      obtain ⟨p,φ,arc,l,iso⟩ := frame14 arcs lap shift rev
      have lift {i j : Fin n} {t} (a : linkAt L t i j) :
          DiskCover.d (p (σ i)) (p (σ j)) ≤ 4*s := by
        rw [iso]
        exact edge_distance w (edge_at ok a)
      have E := lift e
      have F := lift b'
      have G := lift c'
      have H := lift d'
      apply forbidden lt arc l (p (σ x)) <;>
        simp only [Function.comp_apply,← eq] <;> assumption
    · contradiction

end DiskCover.Frontier

namespace DiskCover.Frontier
open Plantri Plantri.FixedRim TwentyOne Finset
variable {n B : ℕ} {g : Mesh n} {L : List (Face n)} {R : List (Pair n)}
variable {i j k : Fin n} {σ : Equiv.Perm (Fin n)}

theorem following {f : Face n} (p : sideOf (i,j) f) (q : sideOf (j,k) f)
    (d : f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1) : tip f i=k := by
  obtain ⟨a,b,c⟩ := f
  simp [sideOf] at p q
  simp only [tip] at *
  grind

def follows (L : List (Face n)) (a : ℕ) (i j k : Fin n) :=
  match L[a]? with
  | none => false
  | some f => decide (sideOf (i,j) f ∧ sideOf (j,k) f)

theorem tip_at (surf : Surface g) (ok : ∀ f ∈ L.toFinset, seen g σ f)
    {a} (e : follows L a i j k) : ∃ y ∈ g.f, sideOf (σ i,σ j) y ∧ tip y (σ i)=σ k := by
  unfold follows at e
  cases h : L[a]? with
  | none => simp [h] at e
  | some x =>
    obtain ⟨y,m,l⟩ := ok x (List.mem_toFinset.mpr (List.mem_of_getElem? h))
    simp only [h,decide_eq_true_eq] at e
    have trans {u v} (p : sideOf (u,v) x) : sideOf (σ u,σ v) y := by
      rw [← sides_mem,l,side_relabel,sides_mem]
      exact p
    exact ⟨y,m,trans e.1,following (trans e.1) (trans e.2) (surf.2.2.2 y m)⟩

abbrev Claim (n : ℕ) := Option (Fin n × ℕ)
def readTip (ts : List (Claim n)) (i : ℕ) := (ts[i]?.join).map Prod.fst

def attest (B : ℕ) (L : List (Face n)) (ts : List (Claim n)) (i : ℕ) :=
  match ts[i]?.join with
  | none => true
  | some (v,a) =>
    if hi : i<n then
      if hj : (i+1)%B<n then follows L a ⟨i,hi⟩ ⟨(i+1)%B,hj⟩ v
      else false
    else false

def lowerBit (x y : Option (Fin n)) :=
  match x,y with
  | some v,some w => v==w
  | _,_ => false

def upperBit (x y : Option (Fin n)) :=
  match x,y with
  | some v,some w => v==w
  | _,_ => true

def orderCut (B : ℕ) (L : List (Face n)) (ts : List (Claim n)) (a : ℕ) :=
  let f := readTip ts
  decide (a<B) && (List.range B).all (attest B L ts) &&
    decide (score B (fun i => upperBit (f i) (f ((i+1)%B))) 0 <
            score B (fun i => lowerBit (f i) (f ((i+1)%B))) a)

theorem rank_mono {a : ℕ} (pos : 0<B) {p q : ℕ → Bool}
    (h : ∀ i < B, p i = true → q i = true) : score B p a ≤ score B q a := by
  apply sum_le_sum
  intro i _
  split
  · rename_i e
    rw [ite_eq_left (h _ (Nat.mod_lt _ pos) e)]
  exact Nat.zero_le _

theorem order_ok {ts : List (Claim n)} {a}
    (surf : Surface g) (mark : first B g.f)
    (fixed : ∀ τ : Equiv.Perm (Fin n), (∀ e ∈ R, τ e.1=e.1 ∧ τ e.2=e.2) →
      ∀ v : Fin n, v.val < B → τ v=v)
    (h : orderCut B L ts a) : ¬ embeds g R L.toFinset := by
  rintro ⟨σ,rim,ok⟩
  simp only [orderCut,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨ha,p⟩,bad⟩ := h
  have pos : 0<B := by omega
  have fact (i : ℕ) (hi : i<B) (v : Fin n) (hv : readTip ts i = some v) :
      σ v ∈ tips B g.f i := by
    have c := p i (List.mem_range.mpr hi)
    unfold readTip at hv
    unfold attest at c
    cases t : ts[i]?.join with
    | none => simp [t] at hv
    | some x =>
      obtain ⟨w,b⟩ := x
      simp only [t,Option.map_some,Option.some.injEq] at hv
      subst w
      simp only [t] at c
      split at c
      · rename_i hn
        split at c
        · rename_i jm
          obtain ⟨y,m,q,u⟩ := tip_at surf ok c
          rw [fixed σ rim ⟨i,hn⟩ hi,fixed σ rim ⟨(i+1)%B,jm⟩ (Nat.mod_lt _ pos)] at q
          rw [fixed σ rim ⟨i,hn⟩ hi] at u
          unfold tips
          rw [dite_eq_left hn,dite_eq_left jm]
          exact mem_image.mpr ⟨y,mem_filter.mpr ⟨m,q⟩,u⟩
        contradiction
      contradiction
  unfold first at mark
  have cmp := of_decide_eq_true (List.all_eq_true.mp mark a (List.mem_range.mpr ha))
  apply bad.not_ge
  refine le_trans ?_ (le_trans cmp ?_)
  · apply rank_mono pos
    intro i hi e
    unfold lowerBit at e
    split at e
    · rename_i v w q r
      have t : v=w := by simpa using e
      subst w
      exact decide_eq_true ⟨σ v,fact _ hi _ q,fact _ (Nat.mod_lt _ pos) _ r⟩
    contradiction
  apply rank_mono pos
  intro i hi e
  unfold upperBit
  split
  · rename_i v w q r
    exact beq_iff_eq.mpr (σ.injective ((of_decide_eq_true e) _ (fact _ hi _ q)
      _ (fact _ (Nat.mod_lt _ pos) _ r)))
  rfl

end DiskCover.Frontier

namespace DiskCover.Frontier
open Plantri Plantri.FixedRim TwentyOne Finset AngleDag Real
variable {n : ℕ} {g : Mesh n} {L : List (Face n)} {σ : Equiv.Perm (Fin n)}
variable {i j v : Fin n} {z : Layout n} {s : ℝ} {u : ℕ → Fin n} {θ : ℕ → ℝ}
variable {R : List (Pair n)}

theorem joint {a} (ok : ∀ f ∈ L.toFinset, seen g σ f)
    (l : linkAt L a i v) (r : linkAt L a j v) :
    together g.f (σ v) (σ i) (σ j) := by
  unfold linkAt at l r
  cases e : L[a]? with
  | none => simp [e] at l
  | some x =>
    obtain ⟨y,m,c⟩ := passes (ok _ (List.mem_toFinset.mpr (List.mem_of_getElem? e)))
    simp [e,touch,or_assoc] at l r
    exact decide_eq_true ⟨y,m,by simpa using c _ l.2,by simpa using c _ l.1,
      by simpa using c _ r.1⟩

inductive Ticket (n : ℕ) where
  | direct (a : ℕ)
  | via (x : Fin n) (a b : ℕ)
  | center (a b : ℕ)

def support (L : List (Face n)) (v i j : Fin n) (w : ℤ) : Ticket n → Bool
  | .direct a => decide (1770000 ≤ w) && linkAt L a i j
  | .via x a b => decide (2895000 ≤ w) && linkAt L a i x && linkAt L b j x
  | .center a b =>
    decide ((if i=j then 562000 else if a=b then 1000000 else 1770000 : ℤ) ≤ w)
      && linkAt L a i v && linkAt L b j v

theorem support_ok (ok : ∀ f ∈ L.toFinset, seen g σ f)
    (w : Witness g z s) (lt : s < limit) (origin : d (0,0) (z (σ v)) ≤ s)
    {p q : ℝ} (half : q-p ≤ π)
    (l : d (Plantri.pt p) (z (σ i)) ≤ s) (r : d (Plantri.pt q) (z (σ j)) ≤ s)
    {c : ℤ} {t : Ticket n} (test : support L v i j c t) : q-p ≤ (c:ℝ)*Grid.unit := by
  have mono {a b : ℤ} (m : a ≤ b) : (a:ℝ)*Grid.unit ≤ (b:ℝ)*Grid.unit :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast m) (by unfold Grid.unit; positivity)
  cases t with
  | direct a =>
    simp only [support,Bool.and_eq_true,decide_eq_true_eq] at test
    apply le_trans _ (mono test.1)
    push_cast
    exact TwentyOne.direct lt half l r (edge_distance w (edge_at ok test.2))
  | via x a b =>
    simp only [support,Bool.and_eq_true,decide_eq_true_eq] at test
    apply le_trans _ (mono test.1.1)
    push_cast
    exact hop lt half l r (edge_distance w (edge_at ok test.1.2))
      (edge_distance w (edge_at ok test.2))
  | center a b =>
    simp only [support,Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨cost,x⟩,y⟩ := test
    apply le_trans (fee_ok w lt origin g.f (Subset.refl _) half l r)
    apply mono
    have m : edge (mesh [] g.f) (σ i) (σ v) ∧ edge (mesh [] g.f) (σ j) (σ v) :=
      ⟨edge_at ok x,edge_at ok y⟩
    rw [fee,ite_eq_left m]
    by_cases e : i=j
    · simpa [e] using cost
    rw [ite_eq_right (σ.injective.ne e)]
    rw [ite_eq_right e] at cost
    by_cases t : a=b
    · subst b
      simpa [joint ok x y] using cost
    rw [ite_eq_right t] at cost
    split <;> omega


def supported (L : List (Face n)) (v : Fin n) (e : Bound) (ticket : Option (Ticket n)) :=
  match ticket with
  | none => FaceProjection.primitive [] e
  | some t =>
    let x := e.src
    let y := e.dst
    let k := if y < x then y+14 else y
    let c := e.cost + (if y < x then 10000000 else 0)
    if b : 14 ≤ n then
      let f := fun i => (⟨i%14,lt_of_lt_of_le (Nat.mod_lt _ (by decide)) b⟩ : Fin n)
      decide (x<14 ∧ y<14 ∧ x<k ∧ k≤x+5) && support L v (f x) (f (k-1)) c t
    else false

set_option maxHeartbeats 1000000 in
theorem supported_ok (ok : ∀ f ∈ L.toFinset, seen g σ f)
    (rim : ∀ e ∈ R, σ e.1=e.1 ∧ σ e.2=e.2) (seq : Aligned R u)
    (w : Witness g z s) (lt : s < limit) (origin : d (0,0) (z (σ v)) ≤ s)
    (a : Arcs z s 14 u θ) (lap : θ 14=θ 0+2*π)
    {e : Bound} {ticket} (test : supported L v e ticket) : Holds θ e := by
  cases ticket with
  | none => exact FaceProjection.primitive_ok lt a lap (F:=[]) (by simp [FaceProjection.Meets]) e test
  | some t =>
    obtain ⟨x,y,b⟩ := e
    let k := if y<x then y+14 else y
    let c := b + (if y<x then 10000000 else 0)
    simp only [supported] at test
    by_cases hn : 14 ≤ n
    · rw [dite_eq_left hn] at test
      let f := fun i => (⟨i%14,lt_of_lt_of_le (Nat.mod_lt _ (by decide)) hn⟩ : Fin n)
      change (decide (x<14 ∧ y<14 ∧ x<k ∧ k≤x+5) && support L v (f x) (f (k-1)) c t) = true at test
      simp only [Bool.and_eq_true,decide_eq_true_eq] at test
      obtain ⟨⟨hx,hy,h,l⟩,p⟩ := test
      have id (i : ℕ) : σ (f i) = u (i%14) :=
        fixed_owner seq rim (i:=f i) (Nat.mod_lt _ (by decide))
      have r := stretched a lap
      have upper := span_sum span lt r h.le (show k ≤ 28 by omega)
      have len : (k:ℝ) ≤ (x:ℝ)+5 := by exact_mod_cast l
      have half : twice θ k - twice θ x ≤ π := by
        unfold TwentyOne.cap Grid.unit at upper
        nlinarith only [upper,mul_le_mul_of_nonneg_right len pi_pos.le,pi_pos]
      have left := (r x (by omega)).2 _ ⟨le_rfl,(r x (by omega)).1⟩
      have right := (r (k-1) (by omega)).2 _ ⟨(r (k-1) (by omega)).1,le_rfl⟩
      dsimp only at left right
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at right
      have q := support_ok ok w lt origin half (i:=f x) (j:=f (k-1))
        (by rw [id]; exact left) (by rw [id]; exact right) p
      simp only [Holds,Grid.B]
      by_cases z : y<x
      · simp [k,c,z,TwentyOne.twice,hx,Grid.unit] at q
        unfold Grid.unit
        linarith
      simpa [k,c,z,TwentyOne.twice,hx,hy] using q
    simp [hn] at test

abbrev WalkStep (n : ℕ) := Bound × Option (Ticket n)
def negative (L : List (Face n)) (v : Fin n) (start : ℕ) : ℕ → ℤ → List (WalkStep n) → Bool
  | i,w,[] => decide (i=start ∧ w<0)
  | i,w,(e,t)::es => decide (i=e.src) && supported L v e t &&
      negative L v start e.dst (w+e.cost) es

theorem negative_ok (valid : ∀ e t, supported L v e t → Holds θ e)
    {start : ℕ} {es : List (WalkStep n)} (test : negative L v start start 0 es) : False := by
  suffices ∀ (xs : List (WalkStep n)) (i : ℕ) (w : ℤ), negative L v start i w xs →
      Grid.B (θ start) (θ i) w → False from this es start 0 test (by simp [Grid.B])
  intro xs
  induction xs with
  | nil =>
    intro i w h b
    rw [negative,decide_eq_true_eq] at h
    obtain ⟨rfl,neg⟩ := h
    have k : (w:ℝ)*Grid.unit < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast neg)
      (by unfold Grid.unit; positivity)
    exact k.not_ge (by simpa [Grid.B] using b)
  | cons e xs ih =>
    obtain ⟨e,t⟩ := e
    intro i w h b
    simp only [negative,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨rfl,p⟩,q⟩ := h
    exact ih _ _ q (Grid.link b (valid e t p))


abbrev Rays (n : ℕ) := List (ℕ × List (WalkStep n))
def blocked (L : List (Face n)) (rs : Rays n) :=
  (List.finRange n).all fun v => if v.val < 14 then true else
    match rs[v.val-14]? with
    | none => false
    | some (i,xs) => negative L v i i 0 xs

theorem blocked_ok (seq : Aligned R u) (w : Witness g z s) (lt : s < limit)
    (origin : ∃ v, d (0,0) (z v) ≤ s)
    (a : Arcs z s 14 u θ) (lap : θ 14=θ 0+2*π)
    {rs} (test : blocked L rs) : ¬ embeds g R L.toFinset := by
  rintro ⟨σ,rim,ok⟩
  obtain ⟨x,c⟩ := origin
  obtain ⟨v,rfl⟩ := σ.surjective x
  have large : ¬v.val < 14 := by
    intro low
    obtain ⟨ord,p⟩ := a v.val low
    have m := p _ ⟨le_rfl,ord⟩
    rw [← fixed_owner seq rim low] at m
    have q := diameter_sq m c
    have t := onCircle (θ v.val)
    simp only [d,sub_zero] at q
    unfold sq at t
    unfold limit at lt
    linarith
  have t := List.all_eq_true.mp test v (by simp)
  simp only [large,ite_false] at t
  split at t
  · contradiction
  exact negative_ok (fun _ _ => supported_ok ok rim seq w lt c a lap) t

end DiskCover.Frontier

namespace DiskCover.Frontier
open Finset Plantri Plantri.FixedRim TwentyOne Real ProofDag FaceProjection
variable {n : ℕ} {g h : Mesh n} {τ : Equiv.Perm (Fin n)}
variable {u : ℕ → Fin n} {θ : ℕ → ℝ} {z : Layout n} {s : ℝ}

inductive Action (n : ℕ) where
  | split (i j : Fin n) (m : ℕ) (ks : List (Fin n))
  | budget (jobs : List (Pair n))
  | span (i j v : Fin n) (a b : ℕ)
  | cross (i j k l x y : Fin n) (a b c d : ℕ)
  | radial (rs : Rays n)
  | order (ts : List (Claim n)) (a : ℕ)
  | localCut (cut : LocalCut n)
  | motif (hit : Hit n)

def testEntries (R : List (Pair n)) (entries : List Pattern) (fuel : ℕ)
    (L : List (Face n)) (c : Action n) (ys : List (List (Face n))) :=
  match c with
  | .split i j m ks => splitCheck R L i j m ks && (ys == ks.map fun k => (i,j,k)::L)
  | .budget jobs => exhausted R L fuel jobs
  | .span i j v a b => far L i j v a b
  | .cross i j k l x y a b c d => crosses 14 L i j k l x y a b c d
  | .radial rs => blocked L rs
  | .order ts a => orderCut 14 L ts a
  | .localCut cut => localTest L cut
  | .motif hit => checkHitEntries entries L.toFinset hit

abbrev testAction (R : List (Pair n)) (book : Book) (fuel : ℕ) :=
  testEntries R book.entries fuel

def fastRules (book : Book) (fuel : ℕ) (disk : Disk g) (iso : Relabel g h τ)
    (rim : h.b=(cycle n 14).toFinset) (size : h.f.card ≤ fuel)
    (seq : Aligned (cycle n 14) u) (w : Witness h z s) (lt : s < limit)
    (arcs : Arcs z s 14 u θ) (lap : θ 14=θ 0+2*π)
    (valid : ∀ A, embeds h (cycle n 14) A → simple A = true)
    (origin : ∃ v, DiskCover.d (0,0) (z v) ≤ s)
    (mark : first 14 h.f) (surf : Surface h) :
    Rule (List (Face n)) (Action n) (viable h (cycle n 14)) where
  check := testAction (cycle n 14) book fuel
  sound := by
    intro L c ys p emb
    cases c with
    | split i j m ks =>
      simp only [testAction,testEntries,Bool.and_eq_true,beq_iff_eq] at p
      obtain ⟨k,t,a⟩ := split_ok surf rim valid p.1 emb
      rw [p.2]
      exact ⟨_,List.mem_map.mpr ⟨k,t,rfl⟩,a⟩
    | budget jobs => exact (exhausted_ok (jobs:=jobs) surf rim size emb.1 p emb.2).elim
    | span i j v a b =>
      exact (far_ok (i:=i) (j:=j) (v:=v) (a:=a) (b:=b) seq w lt arcs lap p emb.2).elim
    | cross i j k l x y a b c d =>
      exact (crosses_ok (i:=i) (j:=j) (k:=k) (l:=l) (x:=x) (y:=y)
        (a:=a) (b:=b) (c:=c) (d:=d) disk iso rim p emb.2).elim
    | radial rs => exact (blocked_ok (rs:=rs) seq w lt origin arcs lap p emb.2).elim
    | order ts a =>
      have fix (ρ : Equiv.Perm (Fin n))
          (rr : ∀ e ∈ cycle n 14, ρ e.1=e.1 ∧ ρ e.2=e.2)
          (v : Fin n) (hv : v.val < 14) : ρ v=v :=
        (fixed_owner seq rr hv).trans (Fin.ext (seq _ hv).1)
      exact (order_ok (ts:=ts) (a:=a) surf mark fix p emb.2).elim
    | localCut cut => exact (local_ok (cut:=cut) seq w lt arcs lap p emb.2).elim
    | motif hit => exact (checkHit_ok book hit w lt arcs lap seq p emb.2).elim

theorem fast_root (book : Book) (fuel : ℕ) (disk : Disk g) (iso : Relabel g h τ)
    (rim : h.b=(cycle n 14).toFinset) (size : h.f.card ≤ fuel)
    (seq : Aligned (cycle n 14) u) (w : Witness h z s) (lt : s < limit)
    (arcs : Arcs z s 14 u θ) (lap : θ 14=θ 0+2*π)
    (valid : ∀ A, embeds h (cycle n 14) A → simple A = true)
    (origin : ∃ v, DiskCover.d (0,0) (z v) ≤ s)
    (mark : first 14 h.f) (surf : Surface h) {ns : List (Node (List (Face n)) (Action n))} {xs}
    (done : execute (testAction (cycle n 14) book fuel) [] ns = some ([]::xs)) : False := by
  apply root (fastRules book fuel disk iso rim size seq w lt arcs lap valid origin mark surf) done
  exact ⟨counted_nil,Equiv.refl _,fun _ _ => ⟨rfl,rfl⟩,by simp⟩

set_option maxHeartbeats 1200000 in
theorem fast_no_rim14 {g : Mesh 21} (d : Disk g) (w : FeasibleBelow limit g)
    (size : g.b.card=14) (book : FaceProjection.Book)
    {ns : List (Node (List (Face 21)) (Action 21))} {xs}
    (done : execute (testAction (cycle 21 14) book 26) [] ns = some ([]::xs)) : False := by
  obtain ⟨h,m,σ,u,θ,y,r,iso,seq,small,f,arcs,lap,mark⟩ :=
    generate_best d w span (by omega) (by omega)
  unfold layer at m
  have surf := liftSurface d iso m
  have map := transfer iso f
  obtain ⟨bd,p⟩ := facts m
  rw [size] at bd p seq arcs lap mark
  have a : Arcs (y ∘ σ.symm) r 14 (σ ∘ u) θ := by
    simpa [Arcs] using arcs
  have aligned := align14 (u:=σ ∘ u) seq
  have bound : h.f.card ≤ 26 := by
    have t := face_le iso p
    have r := face_budget d
    have k := card_le_univ g.v
    rw [Fintype.card_fin] at k
    omega
  obtain ⟨v,hv⟩ := witness_origin d f
  exact fast_root book 26 d iso bd bound aligned map small a lap (simple_ok surf p aligned) ⟨σ v,by simpa using hv⟩ (mark _ (Subset.refl _)) surf done

end DiskCover.Frontier

namespace DiskCover.Frontier
open AngleDag
variable {n : ℕ}

-- Decoding is untrusted. Each reconstructed edge is checked by supported.
def decodeStep (n i r : ℕ) : WalkStep n :=
  if r=0 then (⟨i,(i+1)%14,if i=13 then -9153000 else 847000⟩,none)
  else if r=1 then (⟨i,(i+13)%14,if i=0 then 10000000 else 0⟩,none)
  else
    let k := (r-2)%5+1
    let tag := (r-2)/5%3
    let arg := (r-2)/15
    let a := arg%32
    let b := arg/32%32
    let x := arg/1024
    let pair : ℤ × Ticket n :=
      if tag=0 then (1770000,.direct a)
      else if tag=1 then
        if h : x<n then (2895000,.via ⟨x,h⟩ a b) else (0,.direct a)
      else (if k=1 then 562000 else if a=b then 1000000 else 1770000,.center a b)
    (⟨i,(i+k)%14,pair.1-(if 14 ≤ i+k then 10000000 else 0)⟩,some pair.2)

def decodePath (n : ℕ) : ℕ → List ℕ → List (WalkStep n)
  | _,[] => []
  | i,r::rs =>
    let x := decodeStep n i r
    x::decodePath n x.1.dst rs

def unpack (xs : List (ℕ × List ℕ)) : Rays n :=
  xs.map fun x => (x.1,decodePath n x.1 x.2)

theorem unpack_ok {L : List (Plantri.Face n)} {xs} (h : blocked L (unpack xs)) :
    blocked L (xs.map fun x => (x.1,decodePath n x.1 x.2)) := h

end DiskCover.Frontier
