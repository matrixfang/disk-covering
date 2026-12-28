import DiskCovering.N22.Classification.Deficit13
import DiskCovering.N21.Classification.Start21
import DiskCovering.N22.Classification.Angles22

namespace DiskCover.TwentyTwo.Area13.Band
open Real Plantri Plantri.FixedRim TwentyOne Finset
variable {g : Mesh 22} {z : Layout 22} {s : ℝ} (A : Band g z s)
set_option maxHeartbeats 1200000
theorem front (v : V) (a : edge g (A.u 0) v) (b : edge g (A.u 3) v) : False := by
  have t := A.spread (range 4) (range_mono (by decide)) (card_range 4)
  simp only [width,div_eq_mul_inv,← sum_mul,sum_range_sub] at t
  have h := span_sum span22 A.lt A.arcs (show 0 ≤ 4 by decide) (by decide)
  norm_num [arc22,Grid.unit] at h
  obtain ⟨p,q⟩ := A.arcs 0 (by decide)
  obtain ⟨r,u⟩ := A.arcs 3 (by decide)
  have c := (costs (p:=A.θ 0) (q:=A.θ 4) (by linarith [pi_pos]) A.lt
    (q _ ⟨le_rfl,p⟩) (u _ ⟨r,le_rfl⟩) A.wit).2 v a b
  unfold Grid.unit at c
  linarith only [c,t,pi_lt_d20]

theorem separated (i : ℕ) (hi : i < 13) (v : V)
    (a : edge g (A.u i) v) (b : edge g (A.u ((i+3)%13)) v) : False := by
  obtain ⟨cl,inj,ed,θ,ar,lap⟩ := roll hi A.wrap A.lap A.inj A.edges A.arcs
  let B : Band g z s := ⟨A.disk,A.wit,A.lt,A.card,fun j => A.u ((i+j)%13),θ,cl,lap,inj,ed,ar⟩
  apply B.front v _ b
  change edge g (A.u ((i+0)%13)) v
  rwa [add_zero,Nat.mod_eq_of_lt hi]
theorem longArc (i : ℕ) (hi : i < 13) : 0.105 < A.width i := by
  have m := mem_range.mpr hi
  have u := sum_le_sum (s:=(range 13).erase i)
    (fun j hj => (A.lines j (mem_of_mem_erase hj)).2.2)
  rw [sum_sub_distrib,← mul_sum,sum_const,card_erase_of_mem m,card_range] at u
  norm_num at u
  have l := sum_erase_add (range 13) A.width m
  rw [A.widths] at l
  have h := A.upperTotal
  rw [A.full.1,A.total] at h
  norm_num at h
  have p : 0 ≤ A.value i := by
    by_cases b : 0.053 ≤ A.width i
    · linarith only [(A.lines i m).2.1,b]
    obtain ⟨l,r⟩ := A.ends i hi
    obtain ⟨a,t,e,z',eq⟩ := projected (z:=zoom (z (A.u i))) (l:=A.θ i) (r:=A.θ (i+1)) l r
    have v : 0 ≤ a := by linarith [(A.arcs i hi).1]
    have w : a ≤ 0.053 := by unfold width at b; linarith
    have y : size*cos a-t ≤ 1 := by nlinarith only [z',sq_nonneg (size*sin a)]
    have ht : 0 ≤ t := by
      unfold size at y
      nlinarith only [v,w,one_sub_sq_div_two_le_cos (x:=a),y]
    have := sin_nonneg_of_nonneg_of_le_pi v (by linarith [pi_gt_d20])
    unfold value factor
    rw [eq]
    positivity
  linarith only [u,l,p,h,sum_erase_add (range 13) A.value m,pi_gt_d20]

theorem noCenter (i : ℕ) (hi : i < 13) (v : V) (c : d (0,0) (z v) ≤ s)
    (adj : edge g (A.u i) v) : False := by
  obtain ⟨ord,x⟩ := A.arcs i hi
  have h := span_sum span22 A.lt A.arcs (Nat.le_succ i) hi
  norm_num [arc22,Grid.unit] at h
  have r := originStep (by linarith [pi_pos]) A.lt (x _ ⟨le_rfl,ord⟩)
    (x _ ⟨ord,le_rfl⟩) A.wit c adj
  have a := A.longArc i hi
  unfold width at a
  unfold Grid.unit at r
  linarith only [a,r,pi_lt_d20]

end DiskCover.TwentyTwo.Area13.Band
