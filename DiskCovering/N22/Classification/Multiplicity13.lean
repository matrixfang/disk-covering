import DiskCovering.N22.Classification.Eight13

namespace DiskCover.TwentyTwo.Area13
open Real Plantri Finset Polar
noncomputable section
set_option maxHeartbeats 1800000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ}
namespace Band
variable (A : Band g z s)
def spare (a : V) := (fans g a).card * (1320000*U) + 2*(408000*U-A.wid a)
  - ((fans g a).card * A.price a + 2*debt g a)

theorem costSum : ∑ a ∈ outer g, (408000*U-A.wid a) = 304000*U := by
  rw [A.outerEq,sum_image A.injOn,sum_sub_distrib,sum_const,card_range,
    sum_congr rfl (fun i m => A.wid_eq i (mem_range.mp m)),A.widths]
  norm_num
  linarith only [cycle]

include A in
theorem multiplicity (a) (ha : a ∈ outer g) : (fans g a).card ≤ 2 := by
  have t := sum_le_sum A.localFlow
  rw [flux A.disk _ (negFlow g z),A.rimFlow] at t
  unfold pay at t
  rw [fansSum,← mul_sum] at t
  have q := single_le_sum (f:=A.spare) (fun i h => sub_nonneg.mpr (A.siteBudget i h)) ha
  unfold spare at q
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← sum_mul,countMixed,← mul_sum,
    ← mul_sum,A.costSum,A.eight] at q
  push_cast at q
  by_contra! low
  have k : ¬single g a := by unfold single; omega
  have h : (3:ℝ) ≤ (fans g a).card := by exact_mod_cast (show 3 ≤ (fans g a).card by omega)
  simp only [price,debt,ite_eq_right k] at q t
  linarith only [t,q,cycle,up,(A.rim a ha).2.2,mul_le_mul_of_nonneg_right h up.le]

def tariff (a : V) := 2136000*U-2*A.wid a
def expense (f : Face 22) :=
  ∑ a ∈ outer g, if tags g f = {a} then A.tariff a else 0
theorem sumExpense : ∑ f ∈ g.f, A.expense f ≤ 11776000*U := by
  have r (a) (ha : a ∈ outer g) : (fans g a).card * A.tariff a ≤
      (fans g a).card * (1320000*U) + 4*(408000*U-A.wid a) := by
    have c : ((fans g a).card : ℝ) ≤ 2 := by exact_mod_cast A.multiplicity _ ha
    unfold tariff
    linarith only [mul_le_mul_of_nonneg_right c (sub_nonneg.mpr (A.rim a ha).2.2)]
  have q := sum_le_sum r
  rw [sum_add_distrib,← sum_mul,← mul_sum,countMixed,A.costSum,A.eight] at q
  unfold expense
  rw [fansSum]
  push_cast at q
  linarith only [q]

end Band
end
end DiskCover.TwentyTwo.Area13
