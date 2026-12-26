import DiskCovering.N21.Classification.Proof14
import DiskCovering.N21.Classification.Exclude12
namespace Cover21
open DiskCover DiskCover.Plantri DiskCover.Plantri.FixedRim DiskCover.TwentyOne

theorem eliminated12 : Eliminated 21 12 limit := by
  intro g d w h
  exact B12Forest.noB12 d w h

theorem only13 {t : ℝ} (le : t ≤ limit) (imp : Improvement 21 t) :
    ∃ g : Mesh 21, Disk g ∧ FeasibleBelow t g ∧ g.b.card=13 := by
  obtain ⟨g,d,f,h⟩ := onlyTwo eliminated14 le imp
  exact ⟨g,d,f,h.resolve_left (eliminated12.lower le d f)⟩

attribute [local irreducible] FixedRim.layer

theorem reduced13 : ImprovementPreserved (layer 21 13 9) (solution 92) := by
  intro imp
  obtain ⟨g,d,⟨z,s,lt,w⟩,h⟩ := only13 under_limit imp
  obtain ⟨x,m,eq⟩ := generate_span d ⟨z,s,lt.trans_le under_limit,w⟩ span (by omega) (by omega)
  rw [h] at m
  exact ⟨x,m,eq.dominates.below ⟨z,s,lt,w⟩⟩

theorem sufficient13 (remaining : Eliminated 21 13 (solution 92)) :
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Layout 21, Covers c (r^2)} candidate :=
  sufficientAfter14 (eliminated12.lower under_limit) remaining

#print axioms eliminated12
#print axioms eliminated14
#print axioms only13
#print axioms reduced13
#print axioms sufficient13
end Cover21
