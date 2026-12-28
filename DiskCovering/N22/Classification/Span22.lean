import DiskCovering.N21.Classification.Origin21
import DiskCovering.Geometry.Minimum
import DiskCovering.Geometry.Rim.Seven

namespace DiskCover.TwentyTwo
open TwentyOne Plantri Plantri.FixedRim Real Finset
noncomputable section

def cutoff : ℝ := (253252/1000000:ℝ)^2

def arc22 : ℝ := 816000*Grid.unit

theorem span22 : SpanBound cutoff arc22 10 := by
  refine ⟨by unfold arc22 Grid.unit; positivity,?_,?_,?_⟩
  · have h := upperCos 816000 (by decide) 87150 (by decide +kernel)
    norm_num at h
    unfold cutoff arc22
    linarith
  · norm_num [arc22,Grid.unit]; linarith [pi_pos]
  have h := upperCos 8160000 (by decide) 45000 (by decide +kernel)
  norm_num at h
  norm_num [cutoff,arc22]
  rw [← mul_assoc]; norm_num
  linarith

theorem noChord13 {g : Mesh 22} (b : g.b.card = 13)
    (f : FeasibleBelow cutoff g) : NoDiagonal g :=
  no_diagonal span22 (by decide) (by omega) f

end
end DiskCover.TwentyTwo
