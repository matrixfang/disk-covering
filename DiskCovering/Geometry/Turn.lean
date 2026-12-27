import DiskCovering.Reduction.DualBoundary
import Mathlib.Tactic.LinearCombination

namespace DiskCover.Plantri.Force
open Real
noncomputable section

def turn (a : ℝ) (p : P) : P :=
  (cos a * p.1 + sin a * p.2, cos a * p.2 - sin a * p.1)

theorem turn_d (a : ℝ) (p q : P) : d (turn a p) (turn a q) = d p q := by
  unfold d turn
  dsimp
  linear_combination ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * sin_sq_add_cos_sq a

theorem turn_pt (a b : ℝ) : turn a (pt b) = pt (b - a) := by
  simp [turn, pt, cos_sub, sin_sub, mul_comm]

theorem rotated {s : ℝ} {p q : P} (a : ℝ) (h : d p q ≤ s) : d (turn a p) (turn a q) ≤ s := by
  rwa [turn_d]

theorem ends {s : ℝ} {p : P} {a b : ℝ} (h : d (pt b) p ≤ s) :
    d (pt (b - a)) (turn a p) ≤ s := by
  rw [← turn_pt]; exact rotated a h

end
end DiskCover.Plantri.Force
