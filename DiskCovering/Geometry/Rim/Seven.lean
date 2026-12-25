import DiskCovering.Geometry.WheelFaces
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Real Set DiskCover
noncomputable section
namespace Disk8.Wheel
def h : ℝ := π/7
def tau : ℝ := 2*h
def a : ℝ := 2*cos tau
def R : ℝ := 1/(1+a)
def b2 : ℝ := (2-a)/4

theorem hpos : 0 < h := by unfold h; positivity
theorem sumcos : 1 + 2*(cos tau + cos (2*tau) + cos (3*tau)) = 0 := by
  have id (x : ℝ) : 2*sin h*cos x = sin (x+h)-sin (x-h) := by
    rw [sin_add,sin_sub];ring
  have pos : 0 < sin h := sin_pos_of_pos_of_lt_pi hpos (by unfold h;linarith [pi_pos])
  apply (mul_eq_zero.mp (show sin h * (1 + 2*(cos tau + cos (2*tau) + cos (3*tau))) = 0 from ?_)).resolve_left pos.ne'
  have e := id tau
  have f := id (2*tau)
  have g := id (3*tau)
  rw [show tau-h=h by unfold tau;ring] at e
  rw [show 2*tau-h=tau+h by unfold tau;ring] at f
  rw [show 3*tau-h=2*tau+h by unfold tau;ring,show 3*tau+h=π by unfold tau h;ring,sin_pi] at g
  linarith only [e,f,g]

theorem cubic : a^3+a^2-2*a-1 = 0 := by
  have := sumcos
  rw [cos_two_mul,cos_three_mul] at this
  unfold a
  linarith

theorem abounds : 123/100 < a ∧ a < 5/4 := by
  have lo : 1 < a := by
    have e : 0 < tau := by unfold tau h; positivity
    have f : tau < 1 := by unfold tau h; linarith [pi_lt_d4]
    unfold a
    nlinarith [one_sub_sq_div_two_le_cos (x:=tau)]
  constructor
  · by_contra! h
    nlinarith [cubic,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a^2+(223/100)*a+7429/10000 by nlinarith)]
  · by_contra! h
    nlinarith [cubic,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a^2+(9/4)*a+13/16 by nlinarith)]

theorem Rbounds : 4/9 < R ∧ R < 449/1000 := by
  have p : 0 < 1+a := by linarith [abounds.1]
  unfold R; rw [lt_div_iff₀ p,div_lt_iff₀ p]
  constructor <;> linarith [abounds.1,abounds.2]

theorem Req : (1+a)*R = 1 := by
  unfold R; field_simp [show 1+a ≠ 0 by linarith [abounds.1]]

theorem Rsq : R^2 ≤ B := by unfold B; nlinarith [Rbounds.1,Rbounds.2]

theorem hcos : 4*cos h ^ 2 = 2+a := by rw [a,tau,cos_two_mul];ring


-- Unnormalised variance. The three lags contain every unordered pair once.
def var (x : J → ℝ) := (∑ i, (x i)^2) - (∑ i, x i)^2/7
def lag (x : J → ℝ) (k : J) := ∑ i, (x (i+k)-x i)^2

theorem sevenSum (f : J → ℝ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  change (∑ i : Fin 7, f i) = _
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  simp only [← add_assoc]
  rfl

theorem shifted (x : J → ℝ) (k : J) : ∑ i, x (i+k) = ∑ i, x i :=
  Equiv.sum_comp (Equiv.addRight k) x

theorem var_lags (x : J → ℝ) : 7*var x = lag x 1 + lag x 2 + lag x 3 := by
  simp only [var,lag,sevenSum]
  norm_num [show (7:J)=0 from rfl]
  ring

theorem var_nonneg (x : J → ℝ) : 0 ≤ var x := by
  have aux (i : J) : 0 ≤ lag x i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [var_lags x,aux 1,aux 2,aux 3]

def resid (x : J → ℝ) (i : J) := a*x (i+1) - x i - x (i+2)
def plus (x : J → ℝ) (i : J) := x i + x (i+1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem factor (x : J → ℝ) :
    (3*a^2+2*a-2)*(lag x 1 - (2-a)*var x) =
    (2*a-1)*var (resid x) + var (plus (resid x)) + (a^3+a^2-2*a-1)*var x := by
  simp only [var,lag,sevenSum,plus,resid]
  norm_num [show (7:J)=0 from rfl]
  ring

theorem wirtinger (x : J → ℝ) : (2-a)*var x ≤ lag x 1 := by
  have h := factor x
  rw [cubic,zero_mul,add_zero] at h
  have p : 0 < 3*a^2+2*a-2 := by nlinarith [abounds.1]
  have q := mul_nonneg (show 0 ≤ 2*a-1 by linarith [abounds.1]) (var_nonneg (resid x))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (h.symm ▸ add_nonneg q
    (var_nonneg (plus (resid x)))) p)
end Disk8.Wheel
