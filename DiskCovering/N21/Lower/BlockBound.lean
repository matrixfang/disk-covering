import DiskCovering.Geometry.Extrema
namespace Cover21
open DiskCover
noncomputable section
set_option maxHeartbeats 2000000
def loss (a b : P) := -2*dot a (b-a)
theorem loss_eq (a b : P) : loss a b = d a b + DiskCover.sq a - DiskCover.sq b := by
  simp [loss,d,dot,DiskCover.sq]
  ring

def Minor (k m w : ℝ) (v : P) (a b c : ℝ) : Prop :=
  let e := |10^10*w*m*v.1*v.2-b|
  e ≤ 10^10*w*(k+m*v.1^2)-a ∧ e ≤ 10^10*w*(k+m*v.2^2)-c

def energy (k m w : ℝ) (v y : P) := 10^10*w*(k*d v y+m/4*(loss v y)^2)
def quad (a b c x y : ℝ) := a*x^2+2*b*x*y+c*y^2

theorem Minor.bound {k m w a b c : ℝ} {v : P} (h : Minor k m w v a b c) (y : P) :
    quad a b c (y-v).1 (y-v).2 ≤ energy k m w v y := by
  let z := 10^10*w*m*v.1*v.2-b
  let x := y.1-v.1
  let t := y.2-v.2
  have e : 0 ≤ |z| *x^2+2*z*x*t+|z| *t^2 := by
    rcases le_total 0 z with a|a
    · rw [abs_of_nonneg a]
      linarith only [mul_nonneg a (sq_nonneg (x+t))]
    rw [abs_of_nonpos a]
    linarith only [mul_nonneg (neg_nonneg.mpr a) (sq_nonneg (x-t))]
  have u := mul_le_mul_of_nonneg_right h.1 (sq_nonneg x)
  have l := mul_le_mul_of_nonneg_right h.2 (sq_nonneg t)
  unfold z x t at *
  simp only [quad,energy,d,loss,dot,Prod.fst_sub,Prod.snd_sub]
  linarith only [e,u,l]

def Close (x a : ℝ) := |x-a| ≤ 1/10^16 ∧ |a| ≤ 2
private theorem perturb {x a y b w t k m : ℝ} (hx : Close x a) (hy : Close y b)
    (hw : Close w t) (hk : |k| ≤ 2) (hm : |m| ≤ 32) :
    |10^10*w*(k+m*x*y)-10^10*t*(k+m*a*b)| ≤ 1 := by
  have bx : |x| ≤ 3 := abs_le.mpr (by constructor <;> linarith [abs_le.mp hx.1,abs_le.mp hx.2])
  have byy : |y| ≤ 3 := abs_le.mpr (by constructor <;> linarith [abs_le.mp hy.1,abs_le.mp hy.2])
  have p : |k+m*x*y| ≤ 290 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    linarith [mul_le_mul (mul_le_mul hm bx (abs_nonneg _) (by norm_num)) byy (abs_nonneg _) (by norm_num)]
  have h₁ := mul_le_mul hw.1 p (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (mul_le_mul (mul_le_mul hw.2 hm (abs_nonneg _) (by norm_num)) hx.1 (abs_nonneg _) (by norm_num)) byy (abs_nonneg _) (by norm_num)
  have h₃ := mul_le_mul (mul_le_mul (mul_le_mul hw.2 hm (abs_nonneg _) (by norm_num)) hx.2 (abs_nonneg _) (by norm_num)) hy.1 (abs_nonneg _) (by norm_num)
  simp only [← abs_mul] at h₁ h₂ h₃
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃]

theorem verifyMinor {v : P} {k m w a b c x y t : ℝ} (hx : Close v.1 x) (hy : Close v.2 y)
    (hw : Close w t) (hk : |k| ≤ 2) (hm : |m| ≤ 32)
    (h₁ : |10^10*t*(0+m*x*y)-b| ≤ 1)
    (h₂ : a+4 ≤ 10^10*t*(k+m*x*x)) (h₃ : c+4 ≤ 10^10*t*(k+m*y*y)) :
    Minor k m w v a b c := by
  have p := abs_le.mp (perturb hx hy hw (k:=0) (by norm_num) hm)
  have q := abs_le.mp (perturb hx hx hw hk hm)
  have r := abs_le.mp (perturb hy hy hw hk hm)
  unfold Minor
  dsimp only
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [p,q,r,abs_le.mp h₁,h₂,h₃]

#print axioms verifyMinor
#print axioms loss_eq
end
end Cover21
