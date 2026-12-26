import DiskCovering.N21.Classification.Reduce13
import DiskCovering.N21.Classification.Survivor13
namespace Cover21
open DiskCover DiskCover.Plantri DiskCover.TwentyOne

def wheel13 : List (Face 21) := B13Forest.finals.headD []

theorem singleton13 : B13Forest.finals = [wheel13] := by rfl

theorem necessary13 {t : ℝ} (le : t ≤ limit) (imp : Improvement 21 t) :
    ContinuousCase 13 wheel13 t := by
  obtain ⟨L,m,p⟩ := reach13 le imp B13Forest.checked
  rw [singleton13,List.mem_singleton] at m
  exact m ▸ p

theorem sufficientWheel (lower : ¬ ContinuousCase 13 wheel13 (solution 92)) :
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Layout 21, Covers c (r^2)} candidate :=
  goal_iff.mpr fun imp => lower (necessary13 under_limit imp)

#print axioms necessary13
#print axioms sufficientWheel
end Cover21
