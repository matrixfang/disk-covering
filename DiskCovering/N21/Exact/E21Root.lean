import DiskCovering.N21.Exact.E21Taylor
namespace Cover21.Newton
noncomputable section
set_option maxRecDepth 4096
def A := (LinearEquiv.ofBijective J jac_bij).symm
theorem right (x : Z) : J (A x) = x :=
  (LinearEquiv.ofBijective J jac_bij).apply_symm_apply x

def T (x : Z) := x - A (F x)

theorem contraction {x z : Z} (hx : x ∈ box) (hz : z ∈ box) :
    ‖T x - T z‖ ≤ (1/2) * ‖x-z‖ := by
  have h := coercive (T x - T z)
  have e : J (T x - T z) = -(F x - F z - J (x-z)) := by
    unfold T
    simp only [map_sub,right]
    abel
  rw [e,norm_neg] at h
  linarith only [h,remainder hx hz,norm_nonneg (x-z)]

theorem in_box (x : Z) : x ∈ box ↔ ‖x-mid‖ ≤ 1/10^65 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/10^65)]
  simp only [box,Set.mem_ofPred_eq,Pi.sub_apply,Real.norm_eq_abs]

theorem maps : Set.MapsTo T box box := by
  have hm : mid ∈ box := by rw [in_box]; simp
  have err : ‖T mid - mid‖ ≤ (1/2) * (1/10^65) := by
    have he := coercive (A (F mid))
    rw [right] at he
    rw [show T mid - mid = -A (F mid) by unfold T; abel,norm_neg]
    linarith only [he,residual]
  intro x hx
  rw [in_box]
  have tri := norm_add_le (T x - T mid) (T mid - mid)
  rw [sub_add_sub_cancel] at tri
  linarith only [tri,contraction hx hm,(in_box x).mp hx,err]

theorem root_unique : ∃! z, Root z := by
  have hy (v : Z) : A v = 0 ↔ v = 0 := by simp
  apply root_of_contraction A hy (⟨1/2, by norm_num⟩ : NNReal) maps
  constructor
  · change (1:ℝ)/2 < 1
    norm_num
  apply LipschitzWith.of_dist_le_mul
  intro x z
  change dist (T x.val) (T z.val) ≤ (1/2 : ℝ) * dist x.val z.val
  rw [dist_eq_norm,dist_eq_norm]
  exact contraction x.property z.property

#print axioms root_unique
end
end Cover21.Newton
