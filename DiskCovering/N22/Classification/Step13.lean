import DiskCovering.N22.Classification.Cuts13
import DiskCovering.N22.Classification.Four13

namespace DiskCover.TwentyTwo.Area13
open Real Plantri Plantri.FixedRim Finset Winding Polar
noncomputable section
set_option maxHeartbeats 1800000
variable {g : Mesh 22} {z : Layout 22} {s : ℝ}
def ρ (p : P) := 3.948 * ‖(⟨p.1,p.2⟩ : ℂ)‖
theorem nneg (p : P) : 0 ≤ ρ p := by unfold ρ; positivity
theorem polar (p : P) :
    ρ p*cos (angle p) = 3.948*p.1 ∧ ρ p*sin (angle p) = 3.948*p.2 := by
  unfold ρ angle
  rw [mul_assoc,mul_assoc,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  exact ⟨rfl,rfl⟩
theorem flip {u v a : ℝ} (h : Polar.Hit u v a) : Polar.Hit v u (-a) := by
  unfold Polar.Hit at *
  rw [cos_neg]
  linarith
theorem fromMeet {u v : P} (l : s < cutoff) (h : d u v ≤ s) :
    Polar.Hit (ρ u) (ρ v) (angle u - angle v) := by
  have t := Polar.scaled (R:=3.948) (p:=u) (c:=v) (by norm_num) (by unfold cutoff at l; linarith) h
  apply polarHit (p:=v) (polar v).1 (polar v).2
  rwa [(polar u).1,(polar u).2]

theorem localStep {d t r w a : ℝ} (lo : 2.948 ≤ d) (rim : Polar.Hit 3.948 d w)
    (hw : w ≤ π) (ht : d-1 ≤ t) (hr : 0 ≤ r) (h : Polar.Hit t r (-a)) :
    0 < cos a ∧ |Winding.turn a| + w ≤ 1068000*U := by
  have p : 0 < cos a := by
    by_contra! neg
    have u : 1 < t := by linarith
    unfold Polar.Hit at h
    rw [cos_neg] at h
    nlinarith only [h,u,sq_nonneg r,mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2*t*r from mul_nonneg (by linarith) hr) neg]
  obtain ⟨k,e,u,v⟩ := spec a
  have m : Polar.Hit t r |Winding.turn a| := by
    unfold Polar.Hit at *
    rw [cos_abs,e,zsmul_eq_mul,cos_sub_int_mul_two_pi]
    rwa [cos_neg] at h
  exact ⟨p,halfStep lo rim hw ht hr m (abs_le.mpr ⟨u,v.le⟩)⟩

def δ (z : Layout 22) (a b : V) := delta (angle (z a)) (angle (z b))
theorem anti (z : Layout 22) (a b : V) : δ z a b = -δ z b a := by
  unfold δ delta
  ring

theorem oneStep {a b c : V} {p : P} {w : ℝ} (l : s < cutoff)
    (rim : Polar.Hit 3.948 (ρ (z a)) w) (hw : w ≤ π)
    (h : d p (z a) ≤ s) (u : d p (z b) ≤ s) (v : d p (z c) ≤ s) :
    δ z a b + δ z b c + δ z c a = 0 ∧
    δ z a b + δ z c a + 2*w ≤ 2136000*U := by
  have q := fromMeet l h
  have lo : 2.948 ≤ ρ (z a) := by
    linarith [(Polar.radial (by norm_num) (nneg _) rim).1]
  have ht := (Polar.radial (nneg _) (nneg _) q).2.le
  have make (i) (m : d p (z i) ≤ s) :=
    localStep (a:=angle (z i)-angle p) lo rim hw ht (nneg (z i)) (by
      rw [neg_sub]; exact fromMeet l m)
  obtain ⟨A,_⟩ := make a h
  obtain ⟨B,y⟩ := make b u
  obtain ⟨C,t⟩ := make c v
  unfold δ
  rw [local_delta A B,local_delta B C,local_delta C A]
  constructor
  · ring
  linarith only [y,t,le_abs_self (Winding.turn (angle (z b)-angle p)),neg_le_abs (Winding.turn (angle (z c)-angle p))]

theorem sideShadow {a b : V} {w : ℝ} (l : s < cutoff)
    (rim : Polar.Hit 3.948 (ρ (z a)) w) (h : d (z a) (z b) ≤ 4*s) :
    |δ z a b| ≤ 1200000*U := by
  have lo : 2.948 ≤ ρ (z a) := by
    linarith [(Polar.radial (by norm_num) (nneg _) rim).1]
  have e : Polar.Hit (ρ (z a)/2) (ρ (z b)/2) (angle (z b)-angle (z a)) := by
    have k := Polar.scaled (R:=1.974) (p:=z b) (c:=z a) (s:=4*s) (by norm_num)
      (by unfold cutoff at l; linarith) (by unfold d at *; linarith)
    have m (x : P) : ρ x/2*cos (angle x) = 1.974*x.1 ∧ ρ x/2*sin (angle x) = 1.974*x.2 := by
      constructor <;> linarith only [(polar x).1,(polar x).2]
    have r := polarHit (p:=z a) (t:=ρ (z b)/2) (x:=angle (z b)) (m _).1 (m _).2
      (by rwa [(m _).1,(m _).2])
    unfold Polar.Hit at *
    linarith
  have bd (x) (eq : cos x = cos (angle (z b)-angle (z a))) : |Winding.turn x| ≤ 1200000*U := by
    obtain ⟨k,h,q,r⟩ := spec x
    apply shadow lo (nneg (z b)) _ (abs_le.mpr ⟨q,r.le⟩)
    unfold Polar.Hit
    rw [cos_abs,h,zsmul_eq_mul,cos_sub_int_mul_two_pi,eq]
    exact e
  unfold δ delta
  have u := abs_le.mp (bd _ rfl)
  have v := abs_le.mp (bd (angle (z a)-angle (z b)) (by rw [← cos_neg,neg_sub]))
  apply abs_le.mpr
  constructor <;> linarith
end
end DiskCover.TwentyTwo.Area13
