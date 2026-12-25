import DiskCovering.Geometry.Rim.Seven
open Real Set DiskCover
noncomputable section
namespace Disk8.Wheel

theorem tangent {l r t x k : ℝ} (ht : t ∈ Icc l r) (hx : x ∈ Icc l r)
    (bound : ∀ y ∈ Icc l r, k ≤ cos y) :
    2 - 2*cos t + 2*sin t*(x-t) + k*(x-t)^2 ≤ 2 - 2*cos x := by
  let f := fun y => 2 - 2*cos y - 2*sin t*(y-t) - k*(y-t)^2
  let g := fun y => 2*sin y - 2*sin t - 2*k*(y-t)
  have df (y : ℝ) : HasDerivAt f (g y) y := by
    have d := (hasDerivAt_id' y).sub_const t
    have hm := (((hasDerivAt_cos y).const_mul 2).const_sub 2).sub (d.const_mul (2*sin t))
    convert hm.sub ((d.pow 2).const_mul k) using 1
    simp [g];ring
  have dg (y : ℝ) : HasDerivAt g (2*cos y - 2*k) y := by
    convert (((hasDerivAt_sin y).const_mul 2).sub_const (2*sin t)).sub
      (((hasDerivAt_id' y).sub_const t).const_mul (2*k)) using 1
    ring
  have inc : MonotoneOn g (Icc l r) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun y _ => (dg y).continuousAt.continuousWithinAt)
      (fun y _ => (dg y).hasDerivWithinAt)
      (fun y hy => by linarith [bound y (interior_subset hy)])
  have z : g t = 0 := by simp [g]
  have cf : Continuous f := continuous_iff_continuousAt.mpr (fun y => (df y).continuousAt)
  have hmin : f t ≤ f x := by
    rcases le_total t x with h|h
    · have up : MonotoneOn f (Icc t x) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) cf.continuousOn
          (fun y _ => (df y).hasDerivWithinAt)
          (fun y hy => by
            have p : y ∈ Icc t x := interior_subset hy
            exact z.ge.trans (inc ht ⟨ht.1.trans p.1,p.2.trans hx.2⟩ p.1))
      exact up (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    · have dn : AntitoneOn f (Icc x t) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) cf.continuousOn
          (fun y _ => (df y).hasDerivWithinAt)
          (fun y hy => by
            have p : y ∈ Icc x t := interior_subset hy
            exact (inc ⟨hx.1.trans p.1,p.2.trans ht.2⟩ ht p.2).trans z.le)
      exact dn (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  unfold f at hmin
  linarith only [hmin]

theorem strong (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 209*π/700) :
    2 - 2*cos tau + 2*sin tau*(x-tau) + 14/25*(x-tau)^2 ≤ 2 - 2*cos x := by
  apply tangent (l:=0) (r:=209*π/700) _ ⟨lo,hi⟩
  · intro y hy
    have l := hy.1
    have u : y ≤ 938/1000 := by linarith [hy.2,pi_lt_d4]
    nlinarith [one_sub_sq_div_two_le_cos (x:=y)]
  · constructor <;> unfold tau h <;> linarith [pi_pos]

theorem weak (x t : ℝ) :
    2 - 2*cos t + 2*sin t*(x-t) + (-1)*(x-t)^2 ≤ 2 - 2*cos x :=
  tangent (l:=min t x) (r:=max t x) ⟨min_le_left ..,le_max_left ..⟩
    ⟨min_le_right ..,le_max_right ..⟩ (fun y _ => neg_one_le_cos y)
end Disk8.Wheel
