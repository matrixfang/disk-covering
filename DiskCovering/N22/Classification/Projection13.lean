import DiskCovering.N22.Classification.Polar22
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace DiskCover.TwentyTwo.Area13
open Real Plantri Finset
noncomputable section
set_option maxHeartbeats 2400000
abbrev size : ℝ := 3.94863
abbrev factor : ℝ := 4.44863
def cubic (a : ℝ) := a-a^3/6
def height (c m a : ℝ) := c+m*cubic a-size*a^2/2
def slope (c m b : ℝ) :=
  (1-b^2/2)*height c m b+cubic b*(m*(1-b^2/2)-size*b)

theorem support {a b c m : ℝ} (ha : 0 ≤ a) (aa : a ≤ 0.26)
    (hb : 0 ≤ b) (bb : b ≤ 0.26) (hm : 3 ≤ m) (hg : height c m b ≤ 4) :
    cubic b * height c m b + slope c m b*(a-b) ≤ cubic a * height c m a := by
  let q := 1-(a^2+a*b+b^2)/6
  let h := m*q-size*(a+b)/2
  have ql : 0.95 ≤ q := by
    unfold q
    nlinarith [mul_le_mul aa bb hb (by norm_num)]
  have hh : 0.95*m-1.1 ≤ h := by
    unfold h size
    nlinarith
  have e : 0 ≤ q*h - height c m b*((a+2*b)/6) -
      cubic b*(size/2+m*((a+2*b)/6)) := by
    have k := mul_le_mul ql hh (by linarith) (by linarith)
    have p := mul_le_mul_of_nonneg_right hg (show 0 ≤ (a+2*b)/6 by positivity)
    have u : 0 ≤ m := by linarith
    have r : cubic b ≤ 0.26 := by
      unfold cubic
      linarith [pow_nonneg hb 3]
    have t := mul_le_mul_of_nonneg_right r (show 0 ≤ size/2+m*((a+2*b)/6) by unfold size; positivity)
    have s := mul_le_mul_of_nonneg_left (show (a+2*b)/6 ≤ 0.13 by linarith) u
    unfold size at *
    linarith
  have r := mul_nonneg (sq_nonneg (a-b)) e
  unfold h q slope height cubic at *
  linarith only [r]

def projection (z : P) (l r : ℝ) :=
  ((sin r-sin l)*z.1 - (cos r-cos l)*z.2)/2

theorem projected {z : P} {l r : ℝ}
    (L : d (size*cos l,size*sin l) z ≤ 1) (H : d (size*cos r,size*sin r) z ≤ 1) :
    ∃ (a t : ℝ), a = (r-l)/2 ∧ (size*cos a-t)^2+(size*sin a)^2 ≤ 1 ∧
      projection z l r = sin a*t := by
  let a := (r-l)/2
  let m := (r+l)/2
  let t := cos m*z.1+sin m*z.2
  refine ⟨a,t,rfl,?_,?_⟩
  · have el : l=m-a := by unfold m a; ring
    have er : r=m+a := by unfold m a; ring
    unfold d at L H
    rw [el] at L
    rw [er] at H
    simp only [cos_add,sin_add,cos_sub,sin_sub] at L H
    have eq : t^2 ≤ z.1^2+z.2^2 := by
      unfold t
      linarith only [sq_nonneg (sin m*z.1-cos m*z.2),
        congrArg ((z.1^2+z.2^2)*·) (cos_sq_add_sin_sq m)]
    have E := congrArg ((size^2*(cos a^2+sin a^2))*·) (cos_sq_add_sin_sq m)
    unfold t at *
    linarith only [L,H,eq,E]
  · unfold projection t
    rw [show l=m-a by unfold m a; ring, show r=m+a by unfold m a; ring]
    rw [sin_add,sin_sub,cos_add,cos_sub]
    ring

def lower (b y v : ℝ) (a : ℝ) :=
  let c := size-(1+v^2+y^2)/(2*v)
  let m := size*y/v
  factor*(cubic b * height c m b + slope c m b * (a-b))

theorem plane {a t : ℝ} (ha : 0 ≤ a) (aa : a ≤ 0.26)
    (z : (size*cos a-t)^2+(size*sin a)^2 ≤ 1)
    (b y v : ℝ) (ok : 0 ≤ b ∧ b ≤ 0.26 ∧ 0 < v ∧ 0 ≤ y ∧ 3 ≤ size*y/v ∧
      height (size-(1+v^2+y^2)/(2*v)) (size*y/v) b ≤ 4) :
    lower b y v a ≤ factor * (sin a*t) := by
  obtain ⟨hb,bb,hv,hy,hm,hg⟩ := ok
  have s := sin_ge_sub_cube ha
  have co := one_sub_sq_div_two_le_cos (x:=a)
  have l : 0 ≤ t := by
    have u : size*cos a-t ≤ 1 := by nlinarith [sq_nonneg (size*sin a)]
    unfold size at u
    nlinarith
  have bound : height (size-(1+v^2+y^2)/(2*v)) (size*y/v) a ≤ t := by
    have h := mul_le_mul_of_nonneg_left co (show 0 ≤ 2*v*size by unfold size; positivity)
    have k := mul_le_mul_of_nonneg_left s (show 0 ≤ 2*y*size by unfold size; positivity)
    unfold height cubic
    field_simp
    linear_combination 6*h + 6*k + 6*z + 6*sq_nonneg (size*cos a-t-v) + 6*sq_nonneg (size*sin a-y)
  have p : 0 ≤ cubic a := by
    unfold cubic
    nlinarith [mul_nonneg ha (show 0 ≤ 6-a^2 by nlinarith)]
  apply mul_le_mul_of_nonneg_left _ (by unfold factor; norm_num)
  exact (support ha aa hb bb hm hg).trans ((mul_le_mul_of_nonneg_left bound p).trans
    (mul_le_mul_of_nonneg_right s l))

theorem tangent13 {a t : ℝ} (ha : 0 ≤ a) (aa : a ≤ 0.26)
    (z : (size*cos a-t)^2+(size*sin a)^2 ≤ 1) :
    25.90973*a-2.5288 ≤ factor * (sin a*t) := by
  have h := plane ha aa z 0.24166 0.94494 0.32725 (by norm_num [height,cubic,size])
  norm_num [lower, slope, height, cubic,size,factor] at h
  linarith only [h,ha,aa]

theorem tangent4 {a t : ℝ} (ha : 0 ≤ a) (aa : a ≤ 0.26)
    (z : (size*cos a-t)^2+(size*sin a)^2 ≤ 1) :
    19.43356*a-1.02868 ≤ factor * (sin a*t) := by
  have h := plane ha aa z 0.21573 0.84523 0.5344 (by norm_num [height,cubic,size])
  norm_num [lower, slope, height, cubic,size,factor] at h
  linarith only [h,ha,aa]

theorem tangent9 {a t : ℝ} (ha : 0 ≤ a) (aa : a ≤ 0.26)
    (z : (size*cos a-t)^2+(size*sin a)^2 ≤ 1) :
    43.22809*a-6.85023 ≤ factor * (sin a*t) := by
  have h := plane ha aa z 0.25318 0.98903 0.14769 (by norm_num [height,cubic,size])
  norm_num [lower, slope, height, cubic,size,factor] at h
  linarith only [h,ha,aa]
end
end DiskCover.TwentyTwo.Area13
