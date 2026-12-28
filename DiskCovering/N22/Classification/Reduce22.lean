import DiskCovering.N22.Classification.Range22

namespace DiskCover.TwentyTwo
open TwentyOne Plantri Plantri.FixedRim Real Finset
noncomputable section

theorem range22 {g : Mesh 22} {z : Layout 22} {s : ℝ}
    (d : Disk g) (w : Witness g z s) (lt : s < cutoff) :
    13 ≤ g.b.card ∧ g.b.card ≤ 15 := by
  have chord : 4*cutoff ≤ 2-2*cos (833333*Grid.unit) := by
    have h := upperCos 833333 (by decide) 86604 (by decide +kernel)
    norm_num at h
    unfold cutoff
    linarith
  have low := rim_required (m:=12) (by unfold Grid.unit; positivity)
    (by norm_num [Grid.unit]; linarith [pi_pos]) chord (show FeasibleBelow _ g from ⟨z,s,lt,w⟩)
  obtain ⟨_,e⟩ := rimOwners w
  have t : (3.94863:ℝ)^2*s < 1 := by unfold cutoff at lt;linarith
  obtain ⟨D,h,_⟩ := Polar.extractData d w lt (by norm_num : (1:ℝ)<3.94863) t
  have k := Polar.sevenInner D
  rw [card_compl,h,e,Fintype.card_fin] at k
  omega

end
end DiskCover.TwentyTwo
