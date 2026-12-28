import DiskCovering.N22.Classification.Polar22
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace DiskCover.TwentyTwo.Area13
open Real Polar
set_option maxHeartbeats 1600000

theorem tangentSin {x y : ℝ} (h : 0 ≤ x) (l : x ≤ π) (a : 0 ≤ y) (b : y ≤ π) :
    sin x ≤ sin y + cos y*(x-y) := by
  have C := strictConcaveOn_sin_Icc.concaveOn
  rcases lt_trichotomy x y with e|e|e
  · have r := C.le_slope_of_hasDerivAt ⟨h,l⟩ ⟨a,b⟩ e (hasDerivAt_sin y)
    rw [slope_def_field,le_div_iff₀ (by linarith : 0 < y-x)] at r
    linarith
  · simp [e]
  have r := C.slope_le_of_hasDerivAt ⟨a,b⟩ ⟨h,l⟩ e (hasDerivAt_sin y)
  rw [slope_def_field,div_le_iff₀ (by linarith : 0 < x-y)] at r
  linarith

theorem supportSin {x : ℝ} (h : 0 ≤ x) (l : x ≤ π) (n c s : ℤ)
    (ok : 0 ≤ n ∧ n ≤ 5000000)
    (co : cos (n*U) ≤ c/1000000000)
    (lo : cos ((5000000-n)*U) ≤ (5-c)/1000000000)
    (si : cos ((2500000-n)*U) ≤ s/1000000000) :
    sin x ≤ s/1000000000 + c/1000000000*(x-n*U) + 0.00000002 := by
  have v : (0:ℝ) ≤ n := by exact_mod_cast ok.1
  have w : (n:ℝ) ≤ 5000000 := by exact_mod_cast ok.2
  have p := mul_le_mul_of_nonneg_right w up.le
  have a : 0 ≤ n*U := mul_nonneg v up.le
  have b : n*U ≤ π := by linarith only [p,cycle]
  rw [sub_mul,← cycle,cos_pi_sub] at lo
  rw [sub_mul,show 2500000*U=π/2 by linarith only [cycle],cos_pi_div_two_sub] at si
  linarith only [tangentSin h l a b,si,
    mul_le_mul_of_nonneg_right co h,
    mul_le_mul_of_nonneg_right lo a,pi_lt_d20,b]

end DiskCover.TwentyTwo.Area13
