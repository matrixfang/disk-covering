import DiskCovering.N21.Classification.PatternGuard
namespace DiskCover.FaceProjection
open Plantri Plantri.Grid Real AngleDag

def chain (F : Pattern) (start : ℕ) : ℕ → ℤ → List Bound → Bool
  | i,w,[] => decide (i=start ∧ w<0)
  | i,w,e::es => decide (i=e.src) && primitive F e && chain F start e.dst (w+e.cost) es

theorem cycleExclude {F : Pattern} {start : ℕ} {es : List Bound}
    (ok : chain F start start 0 es) : Excluded F := by
  intro n z u θ s lt a lap m
  suffices ∀ (xs : List Bound) (i : ℕ) (w : ℤ), chain F start i w xs →
      B (θ start) (θ i) w → False from this es start 0 ok (by simp [B])
  intro xs
  induction xs with
  | nil =>
    intro i w h b
    rw [chain,decide_eq_true_eq] at h
    obtain ⟨rfl,neg⟩ := h
    have k : (w:ℝ)*Grid.unit < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast neg)
      (by unfold Grid.unit; positivity)
    exact k.not_ge (by simpa [B] using b)
  | cons e xs ih =>
    intro i w h b
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨rfl,p⟩,q⟩ := h
    exact ih _ _ q (link b (primitive_ok lt a lap m e p))

#print axioms cycleExclude
end DiskCover.FaceProjection
