import DiskCovering.N22.Classification.Flow13

namespace DiskCover.TwentyTwo.Area13
open Real Plantri Finset Polar
noncomputable section
set_option maxHeartbeats 2000000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ}

theorem fansSum (g : Mesh 22) (f : V → ℝ) :
    ∑ x ∈ g.f, (∑ a ∈ outer g, if tags g x = {a} then f a else 0) =
    ∑ a ∈ outer g, (fans g a).card * f a := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem countMixed (g : Mesh 22) :
    ∑ a ∈ outer g, ((fans g a).card : ℝ) = (mixed g).card := by
  have h := fansSum g (fun _ => 1)
  simp only [mul_one] at h
  rw [← h]
  have v : ((mixed g).card : ℝ) = ∑ x ∈ g.f, if (tags g x).card = 1 then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp [mixed]
  rw [v]
  apply sum_congr rfl
  intro x _
  by_cases m : (tags g x).card = 1
  · obtain ⟨a,p⟩ := card_eq_one.mp m
    have t : a ∈ outer g := (mem_inter.mp (show a ∈ tags g x by rw [p]; simp)).2
    simp [p,t]
  rw [ite_eq_right m]
  apply sum_eq_zero
  intro a _
  exact ite_eq_right (fun e => m (by rw [e]; simp))

namespace Band
variable (A : Band g z s)
theorem siteBudget (a : V) (ha : a ∈ outer g) :
    (fans g a).card * A.price a + 2*debt g a ≤
    (fans g a).card * (1320000*U) + 2*(408000*U-A.wid a) := by
  have h := (A.rim a ha).2.2
  by_cases k : single g a
  · have b : ((fans g a).card : ℝ) ≤ 1 := by exact_mod_cast (show (fans g a).card ≤ 1 from k)
    simp only [price,debt,ite_eq_left k]
    linarith only [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr h)]
  have b : 2 ≤ ((fans g a).card : ℝ) := by
    unfold single at k
    exact_mod_cast (show 2 ≤ (fans g a).card by omega)
  simp only [price,debt,ite_eq_right k]
  linarith only [h,mul_le_mul_of_nonneg_right b up.le,up]

include A in
theorem rimFlow :
    ∑ e ∈ g.b, flow g z e = 2*π - ∑ a ∈ outer g, 2*debt g a := by
  have eq := sum_congr (s₁:=g.b) (s₂:=g.b) rfl
    (fun e m => show flow g z e = δ z e.1 e.2 - (debt g e.1 + debt g e.2) from ite_eq_left m)
  rw [eq,sum_sub_distrib,A.oneLap,A.rimSum,A.outerEq,sum_image A.injOn]
  simp only [key,sum_add_distrib,← mul_sum]
  have k := sum_range_sub (fun i => debt g (A.u i)) 13
  rw [sum_sub_distrib,A.wrap] at k
  linarith only [k]

include A in
theorem atLeastEight : 8 ≤ (mixed g).card := by
  have t := sum_le_sum A.localFlow
  rw [flux A.disk _ (negFlow g z),A.rimFlow] at t
  unfold pay at t
  rw [fansSum,← mul_sum] at t
  have q := sum_le_sum A.siteBudget
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,countMixed,← mul_sum,← mul_sum,sum_sub_distrib,
    sum_const,nsmul_eq_mul] at q
  have w : ∑ a ∈ outer g, A.wid a = π := by
    rw [A.outerEq,sum_image A.injOn,sum_congr rfl
      (fun i m => A.wid_eq i (mem_range.mp m)),A.widths]
  have c : (outer g).card = 13 := by
    rw [A.outerEq,card_image_of_injOn A.injOn,card_range]
  rw [w,c] at q
  push_cast at q
  by_contra! low
  have h : ((mixed g).card : ℝ) ≤ 7 := by exact_mod_cast (show (mixed g).card ≤ 7 by omega)
  linarith only [t,q,cycle,up,mul_le_mul_of_nonneg_right h up.le]

end Band
end
end DiskCover.TwentyTwo.Area13
