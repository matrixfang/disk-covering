import DiskCovering.N22.Classification.Balance13

namespace DiskCover.TwentyTwo.Area13.Band
open Real Plantri Plantri.FixedRim Finset
noncomputable section
set_option maxHeartbeats 1800000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} (A : Band g z s)

theorem localBalance (f : Face 22) (m : f ∈ g.f) :
    A.balance f.1 f.2.1 f.2.2 ≤ 1.2991+0.45*π := by
  obtain ⟨a,b,c⟩ := f
  have h := A.valid m
  change A.balance a b c ≤ _
  by_cases x : a ∈ outer g
  · by_cases y : b ∈ outer g
    · exact A.borderBound h x y
    by_cases t : c ∈ outer g
    · rw [← A.rot]
      exact A.borderBound h.rot.rot t x
    exact A.mixedBound h x y t
  by_cases y : b ∈ outer g
  · rw [A.rot]
    by_cases t : c ∈ outer g
    · exact A.borderBound h.rot y t
    exact A.mixedBound h.rot y t x
  by_cases t : c ∈ outer g
  · rw [← A.rot]
    exact A.mixedBound h.rot.rot t x y
  have i : (a,b) ∉ g.b := fun f => x (A.outgoing f).1
  have j : (b,c) ∉ g.b := fun f => y (A.outgoing f).1
  have k : (c,a) ∉ g.b := fun f => t (A.outgoing f).1
  have e : tags g (a,b,c) = ∅ := by ext l; simp [tags]; grind
  have r := (A.atFace _ m).1
  have v := (A.faceAngles _ _ _ m).2.2.2
  simp [balance,mark,side,i,j,k,e,angleSplit,x,y,t,v,r]

include A in
theorem eight : (mixed g).card = 8 := by
  have q := sum_le_sum A.localBalance
  have r := flux A.disk (side g) (by intro i j h k; simp [side,h,k])
  have f : ∑ e ∈ g.b, side g e = 13 := by
    rw [sum_congr rfl (fun e m => show side g e = 1 from ite_eq_left m)]
    simp [A.card]
  rw [f] at r
  have l : ∑ x ∈ g.f, mark g x = ((mixed g).card : ℝ) := by
    unfold mark
    rw [← sum_filter]
    simp [mixed]
  unfold balance at q
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    r,l,sum_const,A.full.1,nsmul_eq_mul] at q
  push_cast at q
  have k := A.atLeastEight
  by_contra! ne
  have b : (9:ℝ) ≤ (mixed g).card := by exact_mod_cast (show 9 ≤ (mixed g).card by omega)
  linarith only [A.innerBudget,A.lowerTotal,q,pi_gt_d20,
    mul_le_mul_of_nonneg_left b (show 0 ≤ 0.15*π-0.038 by linarith [pi_gt_d20])]

end
end DiskCover.TwentyTwo.Area13.Band
