import DiskCovering.N21.Classification.Exclude14
import DiskCovering.N21.Classification.After14
namespace Cover21
open DiskCover DiskCover.Plantri DiskCover.TwentyOne

theorem eliminated14 : Eliminated 21 14 limit := by
  intro g d w h
  exact B14Forest.noB14 d w h

theorem reducedAfter14 : ImprovementPreserved twoLayers (solution 92) :=
  preserveTwo eliminated14 under_limit

theorem sufficientAfter14
    (b12 : Eliminated 21 12 (solution 92)) (b13 : Eliminated 21 13 (solution 92)) :
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Layout 21, Covers c (r^2)} candidate :=
  sufficientTwo eliminated14 b12 b13

#print axioms eliminated14
#print axioms reducedAfter14
#print axioms sufficientAfter14
end Cover21
