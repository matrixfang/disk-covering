import DiskCovering.N21.Classification.FastSpan
import DiskCovering.N21.Classification.Radial21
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

#print axioms support_ok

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

#print axioms supported_ok
#print axioms negative_ok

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

#print axioms blocked_ok
end DiskCover.Frontier
