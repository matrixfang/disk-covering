import DiskCovering.N22.Classification.Special13
import DiskCovering.N22.Direct22

namespace DiskCover.TwentyTwo
open Real Plantri Finset
set_option maxHeartbeats 2000000

namespace Area13.Band
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} (A : Band g z s)

theorem rawUpper : ∑ x ∈ g.f, A.rawArea x ≤ 43.0553 := by
  obtain ⟨i,h,k⟩ := A.light
  have hi := mem_compl.mp h
  obtain ⟨n,l,u⟩ := A.innerIndex i hi
  have pos : 2*π ≤ ∑ x ∈ g.f, atV z i x := by
    rw [u]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast l)
  have d : ((star g i).card : ℝ) ≤ 5 := by exact_mod_cast k
  have c : ((mixed g ∩ star g i).card : ℝ) ≤ 3 := by exact_mod_cast A.few i h k
  have q := sum_le_sum (A.eachTest i hi)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,markSum,A.eight,A.rimNSum,
    occSum,countSum,sum_const,A.full.1,nsmul_eq_mul,Nat.cast_ofNat] at q
  have r := mul_le_mul_of_nonneg_left d pi_pos.le
  linarith only [d,c,q,r,pos,A.innerBudget,pi_gt_d20]

include A in
theorem impossible : False := A.rawLower.not_ge (A.rawUpper.trans (by norm_num))
end Area13.Band

namespace Direct
theorem geometric13 : Exclude 13 := by
  intro g z s d w le b
  obtain ⟨A⟩ := Area13.bandExists d w (le.trans_lt candCutStrict) b
  exact A.impossible

end Direct
end DiskCover.TwentyTwo
