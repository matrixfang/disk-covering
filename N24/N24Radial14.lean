import N24Split14
import Project24B14
namespace DiskCover.TwentyFour.Tree14
open Plantri Plantri.FixedRim TwentyOne Finset AngleDag Real Frontier
variable {n : ℕ} {g : Mesh n} {L : List (Face n)} {σ : Equiv.Perm (Fin n)}
variable {i j v : Fin n} {z : Layout n} {s : ℝ} {u : ℕ → Fin n} {θ : ℕ → ℝ}
variable {R : List (Pair n)}

theorem aligned_owner (seq : Aligned14 R u) (rim : ∀ e ∈ R, σ e.1=e.1 ∧ σ e.2=e.2)
    (hi : i.val < 14) : σ i = u i.val := by
  obtain ⟨a,e,m,h⟩ := seq i.val hi
  have q : e.1=i := h.trans (Fin.ext a)
  exact (congrArg σ q.symm).trans ((rim e m).1.trans h)

inductive Ticket (n : ℕ) where
  | direct (a : ℕ)
  | via (x : Fin n) (a b : ℕ)
  | center (a b : ℕ)

def support (L : List (Face n)) (v i j : Fin n) (w : ℤ) : Ticket n → Bool
  | .direct a => decide (1635000 ≤ w) && linkAt L a i j
  | .via x a b => decide (2635000 ≤ w) && linkAt L a i x && linkAt L b j x
  | .center a b =>
    decide ((-1000 : ℤ) ≤ w)
      && linkAt L a i v && linkAt L b j v

theorem support_ok (ok : ∀ f ∈ L.toFinset, seen g σ f)
    (w : Witness g z s) (lt : s < cutoff) (origin : d (0,0) (z (σ v)) ≤ s)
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
    exact Project24B14.direct lt half l r (edge_distance w (edge_at ok test.2))
  | via x a b =>
    simp only [support,Bool.and_eq_true,decide_eq_true_eq] at test
    apply le_trans _ (mono test.1.1)
    push_cast
    exact Project24B14.hop lt half l r (edge_distance w (edge_at ok test.1.2))
      (edge_distance w (edge_at ok test.2))
  | center a b =>
    simp only [support,Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨cost,x⟩,y⟩ := test
    have k := reach l (edge_distance w (edge_at ok x))
    have p0 := onCircle p
    generalize Plantri.pt p = P at *
    generalize z (σ v) = Q at *
    unfold sq at p0
    unfold d at origin k
    unfold cutoff at lt
    linarith only [p0,k,origin,lt,sq_nonneg (P.1-4*Q.1),sq_nonneg (P.2-4*Q.2)]

#print axioms support_ok
def supported (L : List (Face n)) (v : Fin n) (e : Bound) (ticket : Option (Ticket n)) :=
  match ticket with
  | none => Project24B14.primitive [] e
  | some t =>
    let x := e.src
    let y := e.dst
    let k := if y < x then y+14 else y
    let c := e.cost + (if y < x then 10000000 else 0)
    if b : 14 ≤ n then
      let f := fun i => (⟨i%14,lt_of_lt_of_le (Nat.mod_lt _ (by decide)) b⟩ : Fin n)
      decide (x<14 ∧ y<14 ∧ x<k ∧ k≤x+6) && support L v (f x) (f (k-1)) c t
    else false

set_option maxHeartbeats 1000000 in
theorem supported_ok (ok : ∀ f ∈ L.toFinset, seen g σ f)
    (rim : ∀ e ∈ R, σ e.1=e.1 ∧ σ e.2=e.2) (seq : Aligned14 R u)
    (w : Witness g z s) (lt : s < cutoff) (origin : d (0,0) (z (σ v)) ≤ s)
    (a : Arcs z s 14 u θ) (lap : θ 14=θ 0+2*π)
    {e : Bound} {ticket} (test : supported L v e ticket) : Holds θ e := by
  cases ticket with
  | none => exact Project24B14.primitive_ok lt a lap (F:=[]) (by simp [Project24B14.Meets]) e test
  | some t =>
    obtain ⟨x,y,b⟩ := e
    let k := if y<x then y+14 else y
    let c := b + (if y<x then 10000000 else 0)
    simp only [supported] at test
    by_cases hn : 14 ≤ n
    · rw [dite_eq_left hn] at test
      let f := fun i => (⟨i%14,lt_of_lt_of_le (Nat.mod_lt _ (by decide)) hn⟩ : Fin n)
      change (decide (x<14 ∧ y<14 ∧ x<k ∧ k≤x+6) && support L v (f x) (f (k-1)) c t) = true at test
      simp only [Bool.and_eq_true,decide_eq_true_eq] at test
      obtain ⟨⟨hx,hy,h,l⟩,p⟩ := test
      have id (i : ℕ) : σ (f i) = u (i%14) :=
        aligned_owner seq rim (i:=f i) (Nat.mod_lt _ (by decide))
      have r := Project24B14.stretched a lap
      have upper := span_sum Project24B14.tightSpan lt r h.le (show k ≤ 28 by omega)
      have len : (k:ℝ) ≤ (x:ℝ)+6 := by exact_mod_cast l
      have half : Project24B14.twice θ k - Project24B14.twice θ x ≤ π := by
        unfold Project24B14.tightArc Grid.unit at upper
        nlinarith only [upper,mul_le_mul_of_nonneg_right len pi_pos.le,pi_pos]
      have left := (r x (by omega)).2 _ ⟨le_rfl,(r x (by omega)).1⟩
      have right := (r (k-1) (by omega)).2 _ ⟨(r (k-1) (by omega)).1,le_rfl⟩
      dsimp only at left right
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at right
      have q := support_ok ok w lt origin half (i:=f x) (j:=f (k-1))
        (by rw [id]; exact left) (by rw [id]; exact right) p
      simp only [Holds,Grid.B]
      by_cases z : y<x
      · simp [k,c,z,Project24B14.twice,hx,Grid.unit] at q
        unfold Grid.unit
        linarith
      simpa [k,c,z,Project24B14.twice,hx,hy] using q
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

theorem blocked_ok (seq : Aligned14 R u) (w : Witness g z s) (lt : s < cutoff)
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
    rw [← aligned_owner seq rim low] at m
    have q := diameter_sq m c
    have t := onCircle (θ v.val)
    simp only [d,sub_zero] at q
    unfold sq at t
    unfold cutoff at lt
    linarith
  have t := List.all_eq_true.mp test v (by simp)
  simp only [large,ite_false] at t
  split at t
  · contradiction
  exact negative_ok (fun _ _ => supported_ok ok rim seq w lt c a lap) t

#print axioms blocked_ok
end DiskCover.TwentyFour.Tree14
