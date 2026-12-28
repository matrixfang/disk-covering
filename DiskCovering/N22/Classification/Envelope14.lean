import DiskCovering.N22.Classification.Tangent13
import DiskCovering.N22.Classification.Cuts14

namespace DiskCover.TwentyTwo.Polar.Center
open Real
noncomputable section
set_option maxHeartbeats 1800000

def Tangent (a k c : ℝ) := ∀ x, 0 ≤ x → x ≤ π/2 → a*x+k*cos x ≤ c

theorem tanOf {a k c b f : ℝ} (pk : 0 ≤ k) (le : a ≤ k*f)
    (base : ∀ y, 0 ≤ y → y ≤ π → sin y ≤ b+f*y)
    (cap : k*(b+f*(π/2)) ≤ c) : Tangent a k c := by
  intro x h u
  have e := base (π/2-x) (by linarith) (by linarith [pi_pos])
  rw [sin_pi_div_two_sub] at e
  linarith only [mul_le_mul_of_nonneg_right le h,mul_le_mul_of_nonneg_left e pk,cap]

def Cone (d x : ℝ) := 0 ≤ x ∧ x ≤ π/4 ∧ d^2*(1-cos x^2) ≤ 1

theorem zeroCone (d) : Cone d 0 := by simp [Cone];positivity
theorem coneHit {t r x : ℝ} (lt : 1.94863 ≤ t) (pr : 0 ≤ r)
    (hx : 0 ≤ x) (le : x ≤ π) (h : Hit t r x) : Cone t x := by
  have y := boundAny h pr lt le (by have := up;positivity)
    (cosBound 858000 858204000 (by decide +kernel)) (by norm_num)
  norm_num only [Int.cast_ofNat] at y
  exact ⟨hx,by linarith only [y,cycle,up],(tangent (by linarith) pr h le_rfl).le⟩

theorem coneLine {t x a k c : ℝ} (ht : 0 < t) (p : Cone t x) (u : 0 ≤ k)
    (h : Tangent (a/2) (k/2) c) : a*x ≤ c-k/2+k/t^2 := by
  have e := h (2*x) (by linarith [p.1]) (by linarith [p.2.1])
  rw [cos_two_mul] at e
  have m := mul_le_mul_of_nonneg_left p.2.2 u
  rw [ add_comm (c-k/2),← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg t),m]

theorem faceLine {t d x a k c : ℝ} (ht : 0 < t) (hd : 0 < d)
    (large : 1 ≤ t) (h : Hit t d x) (l : 0 ≤ x) (r : x ≤ π) (u : 0 ≤ k)
    (tan : Tangent a (2*k) c) :
    a*x ≤ c-k*((d^2+t^2-1)/(d*t)) := by
  have cap : x ≤ π/2 := by
    by_contra! e
    have y := cos_nonpos_of_pi_div_two_le_of_le e.le (by linarith [pi_pos])
    unfold Hit at h
    nlinarith only [large,h,sq_nonneg d,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*t*d by positivity) y]
  have m : (d^2+t^2-1)/(d*t) ≤ 2*cos x := by
    rw [div_le_iff₀ (by positivity)]
    unfold Hit at h
    linarith
  linarith only [tan x l cap,mul_le_mul_of_nonneg_left m u]

def discr (a b c l n t : ℝ) :=
  4*(a*t^2+n*t)*(c*t^2+n*(t^3-t))-(b*t^2-l)^2

theorem envelope {d t l k m n v z : ℝ} (ld : 2.94863 ≤ d) (lt : 1.94863 ≤ t)
    (hp : 0 ≤ k) (zp : 0 < z) (np : 0 ≤ n) (mp : 0 < m-k/(z^2*2.94863))
    (cert : 0 ≤ discr (m-k/(z^2*2.94863)) (v+k/z^2+2*k/(z*2.94863))
      (m*(R^2-1)-2*k/z-k/2.94863) l n t) :
    l/t^2 + k/d^2 - m*((d^2+R^2-1)/d) - n*((d^2+t^2-1)/(d*t)) + v*(-1) ≤ 0 := by
  let a := m-k/(z^2*2.94863)
  let b := v+k/z^2+2*k/(z*2.94863)
  let c := m*(R^2-1)-2*k/z-k/2.94863
  have pd : 0 < d := by linarith
  have pt : 0 < t := by linarith
  have h : 0 ≤ (a*t^2+n*t)*d^2+(b*t^2-l)*d+(c*t^2+n*(t^3-t)) := by
    change 0 ≤ discr a b c l n t at cert
    unfold discr at cert
    have pa : 0 < a := mp
    apply le_of_mul_le_mul_left _ (show 0 < 4*(a*t^2+n*t) by positivity)
    linarith only [cert,sq_nonneg (2*(a*t^2+n*t)*d+(b*t^2-l))]
  have e : k/d ≤ (k/(z^2*2.94863))*d^2-(k/z^2+2*k/(z*2.94863))*d+(2*k/z+k/2.94863) := by
    field_simp
    nlinarith only [mul_nonneg (mul_nonneg hp (sq_nonneg (d-z))) (sub_nonneg.mpr ld)]
  have s := mul_le_mul_of_nonneg_right e (sq_nonneg t)
  unfold a b c at h
  have q : 0 ≤ m*t^2*d^2 + n*t*d^2 + (v*t^2-l)*d +
      (m*(R^2-1)*t^2+n*(t^3-t))-k/d*t^2 := by linarith only [h,s]
  field_simp at q ⊢
  linarith only [q]


abbrev deg := π/180
def Limit (A B C E F V : ℝ) :=
  ∀ {d t x y w h : ℝ}, 2.94863 ≤ d → 1.94863 ≤ t → t ≤ R →
    Cone t x → 0 ≤ y → y ≤ π → Hit t d y → 0 ≤ w → w ≤ π → Hit R d w →
    Cone d h → A*x + B*y + C*w + E*h - F*M ≤ V*deg

theorem limit {A B C E F V a b c e l k n m v z : ℝ}
    (ta : Tangent (A/2) (l/2) a) (tb : Tangent B (2*n) b)
    (tc : Tangent C (2*(m*R)) c) (te : Tangent (E/2) (k/2) e)
    (cost : a-l/2+b+c+e-k/2+v ≤ V*deg+F*M)
    (p : 0 ≤ l ∧ 0 ≤ k ∧ 0 ≤ n ∧ 0 ≤ m ∧ 0 < z ∧ 0 < m-k/(z^2*2.94863))
    (cert : ∀ t, 1.94863 ≤ t → t ≤ R →
      0 ≤ discr (m-k/(z^2*2.94863)) (v+k/z^2+2*k/(z*2.94863))
        (m*(R^2-1)-2*k/z-k/2.94863) l n t) :
    Limit A B C E F V := by
  intro d t x y w h ld lt rt hx py cy hy pw cw hw hh
  obtain ⟨pl,pk,pn,pm,pz,r⟩ := p
  have dt : 0 < d := by linarith
  have tt : 0 < t := by linarith
  have i := coneLine tt hx pl ta
  have j := faceLine tt dt (by linarith) hy py cy pn tb
  have o := faceLine (by norm_num [R]) dt (by norm_num [R]) hw pw cw
    (mul_nonneg pm (by norm_num [R] : 0 ≤ R)) tc
  have f : m*R*((d^2+R^2-1)/(d*R)) = m*((d^2+R^2-1)/d) := by
    have pr : 0 < R := by norm_num [R]
    field_simp
  rw [f] at o
  have q := coneLine dt hh pk te
  have u := envelope ld lt pk pz pn r (cert t lt rt)
  linarith only [i,j,o,q,u,cost]

theorem single {A V a c l m v : ℝ}
    (ta : Tangent (A/2) (l/2) a) (tc : Tangent 1 (2*(m*R)) c)
    (cost : a-l/2+c+v ≤ V*deg+M)
    (p : 0 ≤ l ∧ 0 ≤ m)
    (cert : ∀ d, 2.94863 ≤ d → d ≤ 4.94863 →
      0 ≤ (m*(d^2+R^2-1)+v*d)*(d-1)^2-l*d)
    {d t x w : ℝ} (ld : 2.94863 ≤ d) (rt : d-1 ≤ t) (hx : Cone t x)
    (pw : 0 ≤ w) (cw : w ≤ π) (hw : Hit R d w) :
    A*x+w-M ≤ V*deg := by
  have dt : 0 < d := by linarith
  have tt : 0 < t := by linarith
  have q := (radial (by norm_num [R]) dt.le hw).2
  have u := cert d ld (by unfold R at q;linarith)
  have i := coneLine tt hx p.1 ta
  have o := faceLine (by norm_num [R]) dt (by norm_num [R]) hw pw cw
    (mul_nonneg p.2 (by norm_num [R] : 0 ≤ R)) tc
  have f : m*R*((d^2+R^2-1)/(d*R)) = m*((d^2+R^2-1)/d) := by
    have pr : 0 < R := by norm_num [R]
    field_simp
  rw [f] at o
  have t' : 0 < d-1 := by linarith
  have e := div_le_div_of_nonneg_left p.1 (show 0 < (d-1)^2 by positivity)
    (pow_le_pow_left₀ t'.le rt 2)
  have s : l/(d-1)^2 - m*((d^2+R^2-1)/d) ≤ v := by
    field_simp
    linarith only [u]
  linarith only [i,o,e,s,cost]
end
end DiskCover.TwentyTwo.Polar.Center
