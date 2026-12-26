import DiskCovering.N21.Classification.Hops21
import DiskCovering.Combinatorics.FaceClosure
namespace DiskCover.TwentyOne
open Plantri Plantri.FixedRim Real
variable {n l : ℕ} {h : Mesh n} {z : Layout n} {s : ℝ}

theorem narrowChord {p q x y : P} (hp : sq p = 1) (hq : sq q = 1)
    (a : d p x ≤ s) (b : d q x ≤ s) (e : d x y ≤ 4*s) (c : d (0,0) y ≤ s) :
    4*d p q + 4 ≤ 65*s := by
  have bound : sq x ≤ 9*s := by
    unfold d at e c
    unfold sq
    linarith only [e,c,sq_nonneg (x.1-3*y.1),sq_nonneg (x.2-3*y.2)]
  unfold sq at hp hq bound
  unfold d at a b ⊢
  linarith only [a,b,hp,hq,bound,sq_nonneg (5*x.1-2*p.1-2*q.1),
    sq_nonneg (5*x.2-2*p.2-2*q.2)]

theorem origin_far {u : ℕ → Fin n} {θ : ℕ → ℝ} (w : Witness h z s)
    (lt : s < limit) (a : Arcs z s 12 u θ) (lap : θ 12 = θ 0 + 2*π)
    {v : Fin n} (c : d (0,0) (z v) ≤ s) {i : ℕ} (hi : i < 12) :
    ¬ edge h (u i) v := by
  intro e
  have pre := span_sum span lt a (Nat.zero_le i) hi.le
  have post := span_sum span lt a (show i+1 ≤ 12 from hi) le_rfl
  norm_num [cap,Grid.unit] at pre post
  obtain ⟨ord,hit⟩ := a i hi
  have len : θ i + 640000*Grid.unit ≤ θ (i+1) := by
    unfold Grid.unit
    linarith [pi_pos]
  have q := narrowChord (onCircle (θ i)) (onCircle (θ i + 640000*Grid.unit))
    (hit _ ⟨le_rfl,ord⟩) (hit _ ⟨le_add_of_nonneg_right (by unfold Grid.unit; positivity),len⟩)
    (edge_distance w e) c
  rw [chord_length] at q
  have co := upperCos 640000 (by decide) 92100 (by decide +kernel)
  norm_num at co
  unfold limit at lt
  linarith

def reserve (l : ℕ) (A : Pack n) : Bool := decide (l = 12 →
  ∃ v : Fin n, l ≤ v.val ∧ ∀ i : Fin n, i.val < l → ¬ edge (mesh [] A) i v)

theorem reserve_ok {u : ℕ → Fin n} {θ : ℕ → ℝ}
    (w : Witness h z s) (lt : s < limit) (origin : ∃ v, d (0,0) (z v) ≤ s)
    (a : Arcs z s l u θ) (lap : θ l = θ 0 + 2*π)
    (seq : ∀ i < l, (u i).val = i) (A : Pack n) (sub : A ⊆ h.f) :
    reserve l A = true := by
  rw [reserve,decide_eq_true_eq]
  rintro rfl
  obtain ⟨v,c⟩ := origin
  refine ⟨v,?_,?_⟩
  · by_contra! low
    obtain ⟨ord,p⟩ := a v.val low
    have m : d (Plantri.pt (θ v.val)) (z (u v.val)) ≤ s := p _ ⟨le_rfl,ord⟩
    rw [show u v.val = v from Fin.ext (seq _ low)] at m
    have q := diameter_sq m c
    have t := onCircle (θ v.val)
    simp only [d,sub_zero] at q
    unfold sq at t
    unfold limit at lt
    linarith
  intro i hi e
  apply origin_far w lt a lap c hi
  rw [show u i.val = i from Fin.ext (seq _ hi)]
  obtain ⟨x,m,b⟩ := e
  exact ⟨x,sub m,b⟩

#print axioms reserve_ok
end DiskCover.TwentyOne
