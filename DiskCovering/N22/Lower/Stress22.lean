import DiskCovering.Geometry.Rim.Seven

namespace DiskCover.TwentyTwo.Stress
open Real Disk8.Wheel
noncomputable section
def b := 2+2*a-2*a^2
def e := b-a+1
def f := -5-3*a+6*a^2
def load := b-1
def q := sin tau
def p := 1+a/2

theorem aRange : 1.246979603717467 ≤ a ∧ a ≤ 1.246979603717468 := by
  have l := abounds.1
  have step (x : ℝ) (h : 1 ≤ x) : 0 < a^2+(x+1)*a+x^2+x-2 := by
    nlinarith [sq_nonneg (a-1),sq_nonneg (x-1)]
  constructor
  · by_contra! g
    linarith only [cubic,mul_pos (sub_pos.mpr g) (step 1.246979603717467 (by norm_num))]
  · by_contra! g
    linarith only [cubic,mul_pos (sub_pos.mpr g) (step 1.246979603717468 (by norm_num))]

theorem qsq : q^2 = 1-a^2/4 := by
  unfold q a
  linarith [sin_sq_add_cos_sq tau]

theorem a2Range : 1.246979603717467^2 ≤ a^2 ∧ a^2 ≤ 1.246979603717468^2 := by
  constructor <;> nlinarith [aRange.1,aRange.2]

theorem qRange : 0.78183148246802 ≤ q ∧ q ≤ 0.78183148246804 := by
  have pos : 0 < q := sin_pos_of_pos_of_lt_pi (by unfold tau h; positivity)
    (by unfold tau h; linarith [pi_pos])
  constructor <;> nlinarith [a2Range.1,a2Range.2,qsq]

theorem weights :
    13840429432 ≤ 10^10*b ∧ 2469796037 ≤ 10^10*(a-1) ∧
    3079785283 ≤ 10^10*(a*(a-1)) ∧ 14178947925 ≤ 10^10*(a*e) ∧
    11370633395 ≤ 10^10*e ∧ 5888099813 ≤ 10^10*f ∧
    7342340372 ≤ 10^10*(a*f) := by
  unfold e b f
  obtain ⟨al,ah⟩ := aRange
  obtain ⟨ll,lh⟩ := a2Range
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith only [al,ah,ll,lh,cubic]

end
end DiskCover.TwentyTwo.Stress
