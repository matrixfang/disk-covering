import DiskCovering.N22.Lower.ArcEnergy22

namespace DiskCover.TwentyTwo
open Real Set
noncomputable section

def radial (u : ℝ) := 2*(1-cos u)
def turn (u : ℝ) := 2*(u-sin u)

theorem radialBound (u : ℝ) : 0 ≤ radial u ∧ radial u ≤ u^2 := by
  unfold radial
  have m := arcMinorant (x:=π) (y:=u+π) (k:= -1) (fun t _ => neg_one_le_cos t)
  rw [cos_add_pi,cos_pi,sin_pi] at m
  exact ⟨by linarith [cos_le_one u],by linarith⟩

theorem turnBound (u : ℝ) : |turn u| ≤ u^2 := by
  have l := arcMinorant (x:=π/2) (y:=π/2+u) (k:= -1) (fun t _ => neg_one_le_cos t)
  have r := arcMinorant (x:=π/2) (y:=π/2-u) (k:= -1) (fun t _ => neg_one_le_cos t)
  rw [cos_add,cos_pi_div_two,sin_pi_div_two] at l
  rw [cos_sub,cos_pi_div_two,sin_pi_div_two] at r
  unfold turn
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def motion (t u : ℝ) := (cos (t+u)-cos t,sin (t+u)-sin t)
def dist2 (p q : ℝ × ℝ) := (p.1-q.1)^2+(p.2-q.2)^2

theorem expansion (t x u v : ℝ) :
    dist2 (motion t u) (motion (t+x) v) =
    2*(cos x-cos (x+(v-u))-sin x*(v-u)) +
    (1-cos x)*(radial u+radial v)+sin x*(turn v-turn u) := by
  have dot (a b : ℝ) : cos a*cos b+sin a*sin b=cos (a-b) := (cos_sub a b).symm
  have r := dot (t+x+v) (t+u)
  have s := dot (t+x) (t+u)
  have z := dot (t+x+v) t
  have k := dot (t+x) t
  have w := dot (t+u) t
  have m := dot (t+x+v) (t+x)
  rw [show t+x+v-(t+u)=x+(v-u) by ring] at r
  rw [show t+x-(t+u)=x-u by ring,cos_sub] at s
  rw [show t+x+v-t=x+v by ring,cos_add x v] at z
  rw [add_sub_cancel_left] at k w m
  simp only [dist2,motion,radial,turn]
  linarith only [r,s,z,k,w,m,sin_sq_add_cos_sq t,sin_sq_add_cos_sq (t+x),
    sin_sq_add_cos_sq (t+u),sin_sq_add_cos_sq (t+x+v)]

theorem pairBound {t x u v w k c r s : ℝ} (hw : 0 ≤ w)
    (lo : c ≤ w*k) (hr : r ≤ w*(1-cos x)+500) (hs : |s-w*sin x| ≤ 500)
    (arc : k*(v-u)^2 ≤ 2*(cos x-cos (x+(v-u))-sin x*(v-u))) :
    c*(v-u)^2 + r*(radial u+radial v)+s*(turn v-turn u)-1000*(u^2+v^2)
      ≤ w*dist2 (motion t u) (motion (t+x) v) := by
  rw [expansion]
  have e (z : ℝ) : |(s-w*sin x)*turn z| ≤ 500*z^2 := by
    rw [abs_mul]
    exact mul_le_mul hs (turnBound z) (abs_nonneg _) (by norm_num)
  have a := mul_le_mul_of_nonneg_right hr (add_nonneg (radialBound u).1 (radialBound v).1)
  linarith only [a,(radialBound u).2,(radialBound v).2,(abs_le.mp (e u)).1,
    (abs_le.mp (e v)).2,mul_le_mul_of_nonneg_left arc hw,mul_le_mul_of_nonneg_right lo (sq_nonneg (v-u))]
end
end DiskCover.TwentyTwo
