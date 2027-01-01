import Reference
import Realized24
namespace Cover24
open DiskCover Gap24

theorem coverRef : Covers (centers solution) (solution 114) := by
  have h := realized
  rw [candidate, Real.sq_sqrt (show 0 ≤ solution 114 by linarith [refS.1])] at h
  exact h

theorem replacement24 (w : P) :
    Covers (replace (centers solution) w) (solution 114) ↔
      ∀ k, d (points (centers solution) (solution 114) k) w ≤ solution 114 :=
  fiveBoxes refBox refS coverRef w

#print axioms replacement24
end Cover24
