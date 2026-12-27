import DiskCovering.N21.Classification.Six21
import DiskCovering.Geometry.Minimum
import DiskCovering.Geometry.Rim.Seven

namespace DiskCover.TwentyTwo
open TwentyOne Plantri Plantri.FixedRim Real Finset
noncomputable section

def cutoff : ℝ := (253252/1000000:ℝ)^2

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
  obtain ⟨hb,e⟩ := rimOwners w
  have b := rim_range (witness_covers d w) hb (lt.trans_le (by norm_num [limit,cutoff]))
  omega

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

def stages := (Icc 13 15).biUnion (fun l => layer 22 l 10)
attribute [local irreducible] stages FixedRim.layer

theorem preserved22 {t : ℝ} (le : t ≤ cutoff) : ImprovementPreserved stages t := by
  rintro ⟨c,s,lt,cov⟩
  obtain ⟨g,z,d,_,w⟩ := same_radius cov (lt.trans_le (le.trans (by norm_num [cutoff])))
  have b := range22 d w (lt.trans_le le)
  obtain ⟨h,m,eq⟩ := generate_span d ⟨z,s,lt.trans_le le,w⟩ span22 (by omega) (by omega)
  have a : h ∈ stages := by
    unfold stages
    exact mem_biUnion.mpr ⟨g.b.card,mem_Icc.mpr b,m⟩
  exact ⟨h,a,eq.dominates.below ⟨z,s,lt,w⟩⟩

end
end DiskCover.TwentyTwo
