import DiskCovering.Geometry.Rim.NineTen
import DiskCovering.Geometry.WheelTangent
namespace DiskCover.Plantri.FixedRim.Nine
open Real Polygon
noncomputable section
def h := π/8
def K := 1 + √2
def R := radius 8
def M := cos h + (K-2)*sin h

theorem constants : 12/5 < K ∧ K^2 = 2*K+1 ∧ K*R = 1 ∧
    cos h = K*sin h ∧ M^2 = (1+K^2)*R^2 ∧ 4*sin h^2 = (K+1)*R^2 := by
  have rt := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have kp : 12/5 < K := by unfold K; nlinarith [sqrt_nonneg (2:ℝ)]
  have kk : K^2 = 2*K+1 := by unfold K; linarith
  have kr : K*R = 1 := by
    unfold R radius
    rw [Nat.cast_ofNat,show 2*π/8 = π/4 by ring,cos_pi_div_four]
    unfold K
    field_simp
  have x : cos h^2 - sin h^2 = √2/2 := by
    have a := cos_two_mul h
    rw [show 2*h = π/4 by unfold h; ring,cos_pi_div_four] at a
    linarith [cos_sq_add_sin_sq h]
  have y : 2*sin h*cos h = √2/2 := by
    rw [← sin_two_mul,show 2*h = π/4 by unfold h; ring,sin_pi_div_four]
  have ss : 4*sin h^2 = 3-K := by unfold K; linarith [cos_sq_add_sin_sq h]
  have eq : cos h = K*sin h := by
    have pos : 0 < sin h := sin_pos_of_pos_of_lt_pi (by unfold h; positivity)
      (by unfold h; linarith [pi_pos])
    apply mul_right_cancel₀ pos.ne'
    unfold K at *
    nlinarith [congrArg (fun z => z*√2) ss]
  have r : R = K-2 := by apply mul_left_cancel₀ (by linarith : K ≠ 0); linarith
  refine ⟨kp,kk,kr,eq,?_,?_⟩
  · rw [M,eq,r]
    linear_combination (K-1)^2 * ss + (-K^2+K+1)*kk
  rw [r]
  linear_combination ss + (1-K)*kk

def F (x : ℝ) := 3*sin x*(cos x + K*sin x - M) - 2*sin x^2
def slope := 3*cos (2*h) + (3*K-2)*sin (2*h) - 3*M*cos h

theorem support {x : ℝ} (lo : 0 ≤ x) (hi : 2*x ≤ arccos (131/200)) :
    (K+1)*R^2 + slope*(x-h) ≤ F x := by
  obtain ⟨kp,_,_,e,_,s⟩ := constants
  have hh : 0 ≤ h := by unfold h; positivity
  have hx : 2*h ≤ arccos (131/200) := by
    have a := arccos_lt_arccos (x := 131/200) (y := cos (π/4)) (by norm_num)
      (by rw [cos_pi_div_four]; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg (2:ℝ)])
      (cos_le_one _)
    rw [arccos_cos (by positivity) (by linarith [pi_pos])] at a
    unfold h
    linarith
  have a := Disk8.Wheel.weak (2*x+π/2) (2*h+π/2)
  have b := Disk8.Wheel.tangent (t:=2*h) (x:=2*x) (l:=0) (r:=arccos (131/200))
    ⟨by positivity,hx⟩ ⟨by positivity,hi⟩ (k := 131/200) (by
      intro y hy
      have t := cos_le_cos_of_nonneg_of_le_pi hy.1 (arccos_le_pi _) hy.2
      rwa [cos_arccos (by norm_num) (by norm_num)] at t)
  have hp := arccos_le_pi (131/200)
  have c := Disk8.Wheel.tangent (t:=π/2-h) (x:=π/2-x) (l:=0) (r:=π/2)
    ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (k:=0)
    (fun y hy => cos_nonneg_of_mem_Icc ⟨by linarith [hy.1,pi_pos],hy.2⟩)
  have mp : 0 ≤ M := by
    rw [M,e]
    have p := sin_nonneg_of_nonneg_of_le_pi hh (by linarith)
    exact add_nonneg (by positivity) (mul_nonneg (by linarith) p)
  have base : F h = (K+1)*R^2 := by rw [F,M]; linarith
  rw [cos_add_pi_div_two,cos_add_pi_div_two,sin_add_pi_div_two] at a
  rw [cos_pi_div_two_sub,cos_pi_div_two_sub,sin_pi_div_two_sub] at c
  rw [← base,F,F,slope]
  rw [cos_two_mul,cos_two_mul] at b
  rw [sin_two_mul,sin_two_mul] at a
  simp only [sin_two_mul,cos_two_mul] at *
  have d := mul_nonneg (show 0 ≤ (3*K-2)*(131/200)-3 by linarith) (sq_nonneg (x-h))
  linarith only [a,mul_le_mul_of_nonneg_left b (show 0 ≤ 3*K-2 by linarith),
    mul_le_mul_of_nonneg_left c mp,d,cos_sq_add_sin_sq x,cos_sq_add_sin_sq h,
    congrArg (fun v => K*v) (cos_sq_add_sin_sq x),congrArg (fun v => K*v) (cos_sq_add_sin_sq h)]

def cr (a b : P) := a.1*b.2-a.2*b.1
def V (z q p : P) := cr (p-z) (q-p) + 3*cr z q

theorem radial_bound {z c q p : P} {s : ℝ} (qc : d q c ≤ s) (pc : d p c ≤ s)
    (pz : d p z ≤ s) :
    cr (c-z) p + cr (c-p) (q-p) ≤
      cr (c-z) z + (K+1)*s - d c z/2 := by
  obtain ⟨kp,kk,_⟩ := constants
  have u : cr (c-p) (q-p) ≤ s := by
    simp only [cr,Prod.fst_sub,Prod.snd_sub,d] at *
    linarith only [qc,pc,sq_nonneg (c.1-p.1-(q.2-c.2)),sq_nonneg (c.2-p.2+(q.1-c.1))]
  have v : cr (c-z) (p-z) ≤ K*s - d c z/2 := by
    have t := mul_le_mul_of_nonneg_left (add_le_add pc pz) (show 0 ≤ K^2 by positivity)
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 4*K)
    simp only [cr,Prod.fst_sub,Prod.snd_sub,d] at *
    have r := congrArg (fun x => x * ((c.1-z.1)^2+(c.2-z.2)^2)) kk
    linarith only [r,t,
      sq_nonneg (K*(2*p.1-c.1-z.1)+(c.2-z.2)),sq_nonneg (K*(2*p.2-c.2-z.2)-(c.1-z.1))]
  simp only [cr,Prod.fst_sub,Prod.snd_sub] at *
  linarith only [u,v]

theorem sector_area {z c q p r y : P} {s : ℝ}
    (qc : d q c ≤ s) (pc : d p c ≤ s) (pz : d p z ≤ s)
    (rc : d r c ≤ s) (yc : d y c ≤ s) (yz : d y z ≤ s) :
    3*cr c (r-q) - d r q ≤ 2*(K+1)*s + V z r y - V z q p := by
  have a := radial_bound (z:=z) rc yc yz
  have b := radial_bound (z:=(z.1,-z.2)) (c:=(c.1,-c.2)) (p:=(p.1,-p.2)) (q:=(q.1,-q.2))
    (s:=s) (by unfold d at *; linarith only [qc]) (by unfold d at *; linarith only [pc])
    (by unfold d at *; linarith only [pz])
  simp only [V,cr,Prod.fst_sub,Prod.snd_sub,d] at *
  linarith only [a,b,sq_nonneg (c.1-z.1-(r.2-q.2)),sq_nonneg (c.2-z.2+(r.1-q.1))]

theorem sector_lower {a x : ℝ} {c : P} (lo : 0 ≤ x) (hi : 2*x ≤ arccos (131/200))
    (u : d (pt (a-x)) c ≤ R^2) (v : d (pt (a+x)) c ≤ R^2) :
    2*((K+1)*R^2 + slope*(x-h)) ≤ 3*cr c (pt (a+x)-pt (a-x)) - d (pt (a+x)) (pt (a-x)) := by
  let H := c.1*cos a + c.2*sin a
  have ca := cos_sq_add_sin_sq a
  have b : (cos x-H)^2 + sin x^2 ≤ R^2 := by
    simp only [d,pt,cos_sub,cos_add,sin_sub,sin_add] at u v
    unfold H
    have w := sq_nonneg (c.1*sin a-c.2*cos a)
    linarith only [u,v,w,congrArg (fun t => t*(c.1^2+c.2^2)) ca,
      congrArg (fun t => t*(cos x^2+sin x^2)) ca]
  obtain ⟨kp,_,_,e,m,_⟩ := constants
  have xp : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi lo (by linarith [arccos_le_pi (131/200),pi_pos])
  have mp : 0 ≤ M := by
    rw [M,e]
    have p := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ h by unfold h; positivity)
      (by unfold h; linarith [pi_pos])
    exact add_nonneg (by positivity) (mul_nonneg (by linarith) p)
  have f : cos x + K*sin x - M ≤ H := by
    have t := mul_le_mul_of_nonneg_left b (show 0 ≤ 1+K^2 by positivity)
    rw [← m] at t
    nlinarith only [mp,t,sq_nonneg (K*(cos x-H)-sin x)]
  have e1 : cr c (pt (a+x)-pt (a-x)) = 2*sin x*H := by
    simp only [H,cr,pt,Prod.fst_sub,Prod.snd_sub,cos_sub,cos_add,sin_add,sin_sub]
    ring
  have e2 : d (pt (a+x)) (pt (a-x)) = 4*sin x^2 := by
    simp only [d,pt,cos_sub,cos_add,sin_add,sin_sub]
    linear_combination 4*sin x^2*ca
  rw [e1,e2]
  have t := support lo hi
  unfold F at t
  linarith only [t,mul_le_mul_of_nonneg_left f xp]

#print axioms sector_lower
#print axioms sector_area
end
end DiskCover.Plantri.FixedRim.Nine
