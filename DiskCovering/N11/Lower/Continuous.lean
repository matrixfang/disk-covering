import DiskCovering.N11.Lower.ZoneTree
import DiskCovering.N11.Lower.Aligned
import DiskCovering.N11.Classification.Preserved

namespace DiskCover.Plantri.FixedRim.Eleven
open Grid

theorem exact_lower {X : Frame11} {s : ℝ} (cap : s ≤ cap11)
    (aligned : Aligned X) (cert : Stress X s) : ¬ Improvement 11 s := by
  intro imp
  obtain ⟨z,r,lt,w⟩ := any_better (cap.trans cap_le_limit) imp
  obtain ⟨t,p,a,h⟩ := localized (lt.trans_le cap) w
  exact lt.not_ge (zone_lower cert aligned a h)

theorem exact_minimum {X : Frame11} {r : ℝ} (pos : 0 ≤ r) (cap : r^2 ≤ cap11)
    (aligned : Aligned X) (cert : Stress X (r^2)) (upper : Covers X.center (r^2)) :
    IsLeast {u : ℝ | 0 ≤ u ∧ ∃ z : Layout 11, Covers z (u^2)} r := by
  refine ⟨⟨pos,_,upper⟩,?_⟩
  rintro u ⟨hu,z,cov⟩
  by_contra! h
  exact exact_lower cap aligned cert ⟨z,_,by nlinarith,cov⟩

#print axioms exact_lower
#print axioms exact_minimum
end DiskCover.Plantri.FixedRim.Eleven
