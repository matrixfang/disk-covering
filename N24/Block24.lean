import Extrema
namespace Cover24
open DiskCover
noncomputable section
set_option maxHeartbeats 2000000
def loss (a b : P) := -2*dot a (b-a)
theorem loss_eq (a b : P) : loss a b = d a b + DiskCover.sq a - DiskCover.sq b := by
  simp [loss,d,dot,DiskCover.sq]
  ring

def Minor (k m : ℝ) (v : P) (a b c : ℝ) : Prop :=
  let e := |10^10*m*v.1*v.2-b|
  e ≤ 10^10*(k+m*v.1^2)-a ∧ e ≤ 10^10*(k+m*v.2^2)-c

def energy (k m : ℝ) (v y : P) := 10^10*(k*d v y+m/4*(loss v y)^2)
def quad (a b c x y : ℝ) := a*x^2+2*b*x*y+c*y^2

theorem Minor.bound {k m a b c : ℝ} {v : P} (h : Minor k m v a b c) (y : P) :
    quad a b c (y-v).1 (y-v).2 ≤ energy k m v y := by
  let z := 10^10*m*v.1*v.2-b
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
private theorem perturb {x a y b m t k h : ℝ} (hx : Close x a) (hy : Close y b)
    (hm : Close m t) (hk : Close k h) :
    |10^10*(k+m*x*y)-10^10*(h+t*a*b)| ≤ 1 := by
  have bx : |x| ≤ 3 := abs_le.mpr (by constructor <;> linarith [abs_le.mp hx.1,abs_le.mp hx.2])
  have byy : |y| ≤ 3 := abs_le.mpr (by constructor <;> linarith [abs_le.mp hy.1,abs_le.mp hy.2])
  have p := mul_le_mul (mul_le_mul hm.1 bx (abs_nonneg _) (by norm_num)) byy (abs_nonneg _) (by norm_num)
  have q := mul_le_mul (mul_le_mul hm.2 hx.1 (abs_nonneg _) (by norm_num)) byy (abs_nonneg _) (by norm_num)
  have r := mul_le_mul (mul_le_mul hm.2 hx.2 (abs_nonneg _) (by norm_num)) hy.1 (abs_nonneg _) (by norm_num)
  simp only [← abs_mul] at p q r
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp p,abs_le.mp q,abs_le.mp r,abs_le.mp hk.1]

theorem verifyMinor {v : P} {k m a b c x y t h : ℝ} (hx : Close v.1 x) (hy : Close v.2 y)
    (hk : Close k h) (hm : Close m t)
    (h₁ : |10^10*(0+t*x*y)-b| ≤ 1)
    (h₂ : a+4 ≤ 10^10*(h+t*x*x)) (h₃ : c+4 ≤ 10^10*(h+t*y*y)) :
    Minor k m v a b c := by
  have p := abs_le.mp (perturb hx hy hm (k:=0) (h:=0) (by norm_num [Close]))
  have q := abs_le.mp (perturb hx hx hm hk)
  have r := abs_le.mp (perturb hy hy hm hk)
  unfold Minor
  dsimp only
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [p,q,r,abs_le.mp h₁,h₂,h₃]
end
end Cover24
