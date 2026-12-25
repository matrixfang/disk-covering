import DiskCovering.Geometry.Rim.NineArea
import DiskCovering.Geometry.Rim.AngleCycles
namespace DiskCover.Plantri.FixedRim.Ten
open Real Polygon
noncomputable section
def h := π/9
def u := sin h
def v := cos h
def R := radius 9
def w := v^2-u^2
def K := v/u
def A := w/(2*u*v)
def L := A
def B := (A^2-1)/(2*A)
def H := 2*R*v
def D' := H*A/u
def J := 2*u/R-u/v
def P' := B*(1-R)/(2*u^2)
def C := (1+D')*J-D'^2/(2*A)
def G := (1+D')*(H+J*u)-D'^2*u/A

theorem trig : u^2+v^2 = 1 ∧ 4*u^2 = 3*R^2 ∧ H = v-R/2 ∧ (1+2*w)*R = 1 := by
  have e : u^2+v^2 = 1 := sin_sq_add_cos_sq h
  have t : w = cos (2*π/9) := by
    rw [show 2*π/9=2*h by unfold h; ring,cos_two_mul]
    unfold w u v at *
    linarith
  have p : 0 < w := by
    rw [t]; apply cos_pos_of_mem_Ioo; constructor <;> linarith [pi_pos]
  have r : (1+2*w)*R=1 := by
    unfold R radius
    rw [Nat.cast_ofNat,←t]
    field_simp
  have a : (1+2*w)*u = √3/2 := by
    have b := sin_three_mul h
    rw [show 3*h=π/3 by unfold h;ring,sin_pi_div_three] at b
    unfold w u v at *
    linear_combination 2*sin h*e - b
  have b : u = R*(√3/2) := by rw [← a]; linear_combination -u*r
  have c : (2*w-1)*v = 1/2 := by
    have b := cos_three_mul h
    rw [show 3*h=π/3 by unfold h;ring,cos_pi_div_three] at b
    unfold w u v at *
    linear_combination -2*cos h*e - b
  refine ⟨e,?_,?_,r⟩
  · rw [b]
    linear_combination R^2*sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold H
  linear_combination v*r - R*c

theorem initial : 3949/10000 < R ∧ R < 395/1000 := by
  have eq := trig.2.2.2
  have e : w = cos (2*π/9) := by
    rw [show 2*π/9=2*h by unfold h; ring,cos_two_mul]
    have p := trig.1
    unfold w u v at *
    linarith
  have p : 3/4 < w := by
    rw [e]
    have a : 0 < 2*π/9 := by positivity
    have q : 2*π/9 < 7/10 := by linarith [pi_lt_d4]
    nlinarith [one_sub_sq_div_two_le_cos (x:=2*π/9)]
  have cubic : 4*w^3 - 3*w = -1/2 := by
    rw [e,← cos_three_mul,show 3*(2*π/9) = π-π/3 by ring,cos_pi_sub,cos_pi_div_three]
    ring
  have l : 766/1000 < w := by
    by_contra! c
    nlinarith only [cubic,mul_nonneg (sub_nonneg.mpr c)
      (show 0 ≤ 4*w^2+4*(766/1000)*w+4*(766/1000)^2-3 by nlinarith)]
  have r : w < 7661/10000 := by
    by_contra! c
    nlinarith only [cubic,mul_nonneg (sub_nonneg.mpr c)
      (show 0 ≤ 4*w^2+4*(7661/10000)*w+4*(7661/10000)^2-3 by nlinarith)]
  constructor
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+2*w by linarith)
    linarith
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+2*w by linarith)
  linarith

theorem uv : 3419/10000 < u ∧ u < 3421/10000 ∧ 9395/10000 < v ∧ v < 94/100 := by
  obtain ⟨a,b⟩ := initial
  obtain ⟨e,f,_⟩ := trig
  have p : 0 < u := sin_pos_of_pos_of_lt_pi (by unfold h; positivity)
    (by unfold h; linarith [pi_pos])
  have q : 0 < v := cos_pos_of_mem_Ioo (by unfold h; constructor <;> linarith [pi_pos])
  have x : 3419/10000 < u := by nlinarith
  have y : u < 3421/10000 := by nlinarith
  exact ⟨x,y,by nlinarith,by nlinarith⟩

theorem numeric :
    119/100 < A ∧ A < 1194/1000 ∧ 0 < B ∧ 0 < L ∧ 0 < K ∧
    257/100 < D' ∧ D' < 261/100 ∧ 0 ≤ P' ∧ P' < 47/100 ∧
    19/10 < C ∧ 0 ≤ G ∧ G < 3 := by
  obtain ⟨a,b,c,d⟩ := uv
  obtain ⟨r,t⟩ := initial
  have pu : 0 < u := by linarith
  have pv : 0 < v := by linarith
  have pr : 0 < R := by linarith
  have l : 119/100 < A := by
    rw [A,lt_div_iff₀ (by positivity),w]
    nlinarith [mul_lt_mul_of_pos_left b pv,mul_lt_mul_of_pos_left d pu]
  have z : A < 1194/1000 := by
    rw [A,div_lt_iff₀ (by positivity),w]
    nlinarith [mul_lt_mul_of_pos_left a pv,mul_lt_mul_of_pos_left c pu]
  have pa : 0 < A := by linarith
  have pb : 0 < B := by unfold B; exact div_pos (by nlinarith) (by positivity)
  have bb : B < 18/100 := by
    rw [B,div_lt_iff₀ (by positivity)]; nlinarith
  have pl : 741/1000 < H := by rw [trig.2.2.1]; linarith
  have ph : H < 743/1000 := by rw [trig.2.2.1]; linarith
  have dl : 257/100 < D' := by rw [D',lt_div_iff₀ pu]; nlinarith
  have dh : D' < 261/100 := by rw [D',div_lt_iff₀ pu]; nlinarith
  have jl : 136/100 < J := by
    unfold J
    have p : 1729/1000 < 2*u/R := by rw [lt_div_iff₀ pr]; linarith
    have q : u/v < 365/1000 := by rw [div_lt_iff₀ pv]; linarith
    linarith
  have jh : J < 138/100 := by
    unfold J
    have p : 2*u/R < 1734/1000 := by rw [div_lt_iff₀ pr]; linarith
    have q : 36/100 < u/v := by rw [lt_div_iff₀ pv]; linarith
    linarith
  have cl : 19/10 < C := by
    have p : D'^2/(2*A) < 29/10 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    unfold C
    nlinarith
  have ch : C < 23/10 := by
    have p : 27/10 < D'^2/(2*A) := by rw [lt_div_iff₀ (by positivity)]; nlinarith
    unfold C
    nlinarith
  have id : G = (1+D')*(H-J*u)+2*C*u := by unfold C G;field_simp;ring
  have x : 0 < H-J*u := by nlinarith
  have y : H-J*u < 3/10 := by nlinarith
  refine ⟨l,z,pb,by unfold L; positivity,by unfold K; positivity,dl,dh,?_,?_,cl,?_,?_⟩
  · unfold P'; exact div_nonneg (mul_nonneg pb.le (by linarith)) (by positivity)
  · rw [P',div_lt_iff₀ (by positivity)]; nlinarith
  · rw [id]; have : 0 < C := by linarith
    have : 0 < D' := by linarith
    positivity
  rw [id]
  nlinarith

theorem balances :
    K^2-1 = 2*K*A ∧ L^2-1 = 2*L*B ∧ D'*u = H*A ∧
    2*u*H = 2*(K+L)*R^2-A*H^2-B*(1-R)^2 := by
  obtain ⟨e,_,_,r⟩ := trig
  obtain ⟨a,_,b,_⟩ := uv
  have pu : 0 < u := by linarith
  have pv : 0 < v := by linarith
  have pa : 0 < A := by linarith [numeric.1]
  have pw : 0 < w := by unfold w; nlinarith [uv.2.1]
  refine ⟨?_,?_,?_,?_⟩
  · unfold A K w
    field_simp
  · unfold B L
    field_simp
  · unfold D'; field_simp
  have p : 2*K*R^2-A*H^2 = 4*u*v*R^2 := by
    unfold A K H w
    field_simp
    linear_combination -2*R^2*e
  have q : 2*L*R^2-B*(1-R)^2 = 8*u*v*w*R^2 := by
    rw [show 1-R=2*w*R by linarith]
    have id : w^2 + (2*u*v)^2 = 1 := by
      unfold w
      linear_combination (u^2+v^2+1)*e
    unfold B L A
    field_simp
    linear_combination -R^2*id
  have t : 2*u*H = 4*u*v*R^2+8*u*v*w*R^2 := by
    unfold H
    linear_combination -4*u*v*R*r
  linarith only [p,q,t]
end
end DiskCover.Plantri.FixedRim.Ten
