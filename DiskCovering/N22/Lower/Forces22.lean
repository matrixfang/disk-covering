import DiskCovering.N22.Classification.Phase22
import DiskCovering.N22.Classification.Target22

namespace DiskCover.TwentyTwo.Stress
open Real Disk8.Wheel
noncomputable section
abbrev Vec := ℝ × ℝ
abbrev Points := ℕ → Vec
def delta (y z : Points) (i : ℕ) : Vec := ((y i).1-(z i).1,(y i).2-(z i).2)
def work (d z : Vec) := 2*(d.1*z.1+d.2*z.2)
def force (d z : Points) (i j : ℕ) := work (d i) (z i) - work (d i) (z j)
def V (t x y : ℝ) : Vec := (candidate*(x*cos t-y*sin t),candidate*(x*sin t+y*cos t))

theorem edge {y z : Points} {i j : ℕ} {w m : ℝ}
    (lt : dist2 (y i) (y j) < candidate^2)
    (eq : dist2 (z i) (z j) = candidate^2)
    (p : 0 < m) (h : m ≤ 10^10*w) :
    m*dist2 (delta y z i) (delta y z j) +
      10^10*(w*force (delta y z) z i j+w*force (delta y z) z j i) < 0 := by
  have pos : 0 < w := by linarith
  have sq : 0 ≤ dist2 (delta y z i) (delta y z j) := by unfold dist2; positivity
  have e := mul_le_mul_of_nonneg_right h sq
  have t := mul_lt_mul_of_pos_left (lt.trans_eq eq.symm) (show 0 < 10^10*w by positivity)
  simp only [force,work,delta,dist2] at t e ⊢
  linarith only [t,e]

theorem unitV (t x y u v : ℝ) (h : (x-u)^2+(y-v)^2=1) :
    dist2 (V t x y) (V t u v)=candidate^2 := by
  simp only [dist2,V]
  linear_combination candidate^2*h + candidate^2*((x-u)^2+(y-v)^2)*(sin_sq_add_cos_sq t)

theorem shiftV (t x y : ℝ) :
    V (t+tau) x y = V t (x*(a/2)-y*q) (x*q+y*(a/2)) := by
  simp only [V,a,q,cos_add,sin_add]
  congr 1 <;> ring

theorem backV (t x y : ℝ) :
    V (t-tau) x y = V t (x*(a/2)+y*q) (-x*q+y*(a/2)) := by
  simp only [V,a,q,cos_sub,sin_sub]
  congr 1 <;> ring

theorem polarV (t : ℝ) :
    V t X q = (cos (t+β),sin (t+β)) ∧ V t X (-q) = (cos (t-β),sin (t-β)) := by
  have c : a = 2*(2*cos (π/7)^2-1) := by unfold a tau h; rw [cos_two_mul]
  have r : candidate = 1/√D₀ := by
    unfold candidate D₀ X p
    rw [qsq,c]
    ring_nf
  simp only [V,r,cos_add,sin_add,cos_sub,sin_sub,polar.1,polar.2,Prod.mk.injEq]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> ring

theorem anchorWork (t u : ℝ) : work (motion t u) (cos t,sin t) = -radial u := by
  simp only [work,motion,radial,cos_add,sin_add]
  linear_combination 2*(cos u-1)*sin_sq_add_cos_sq t
end
end DiskCover.TwentyTwo.Stress
