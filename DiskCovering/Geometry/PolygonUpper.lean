import DiskCovering.Geometry.WheelGeo
open Real DiskCover Disk8.Wheel
noncomputable section
namespace DiskCover.Polygon

def radius (m : ℕ) := 1/(1+2*cos (2*π/m))
def sites (m : ℕ) (i : Fin (m+1)) : P :=
  if i.val = m then (0,0) else ray (i.val*(2*π)/m) (2*radius m*cos (π/m))

variable {m : ℕ}
theorem sector_bound (hm : 5 ≤ m) (t : ℝ) :
    ∃ i : Fin (m+1), i.val ≠ m ∧ cos (π/m) ≤ cos (t-i.val*(2*π)/m) := by
  have mp : (0:ℤ) < m := by omega
  have mr : (0:ℝ) < m := by exact_mod_cast mp
  let x := t*m/(2*π) + 1/2
  let k := ⌊x⌋
  have h : (k:ℝ) ≤ x := Int.floor_le _
  have j : x < (k:ℝ) + 1 := Int.lt_floor_add_one _
  have mod := Int.emod_lt_of_pos k mp
  have nn := Int.emod_nonneg k mp.ne'
  let i : Fin (m+1) := ⟨(k%m).toNat,by omega⟩
  have iv : i.val = (k%m).toNat := rfl
  have eq : (k:ℝ) = i.val + (↑(k/m):ℝ)*m := by
    exact_mod_cast (show k = (i.val:ℤ) + k/m*m by
      rw [iv,Int.toNat_of_nonneg nn,mul_comm,Int.emod_add_mul_ediv])
  refine ⟨i,by omega,?_⟩
  rw [show t-i.val*(2*π)/m = (t-k*(2*π)/m) + (↑(k/m):ℝ)*(2*π) by
    rw [eq];field_simp;ring,cos_add_int_mul_two_pi]
  have pos := pi_pos
  unfold x at h j
  field_simp at h j
  rw [← cos_abs (t-↑k*(2*π)/m)]
  have five : (5:ℝ) ≤ m := by exact_mod_cast hm
  apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ((div_le_iff₀ mr).mpr (by nlinarith))
  rw [abs_le]; constructor <;> field_simp <;> linarith

theorem upper (hm : 5 ≤ m) : Covers (sites m) ((radius m)^2) := by
  have five : (5:ℝ) ≤ m := by exact_mod_cast hm
  have mr : (0:ℝ) < m := by linarith
  have p := pi_pos
  have c : 0 < cos (2*π/m) := cos_pos_of_mem_Ioo
    ⟨by linarith [show 0 < 2*π/m by positivity],by rw [div_lt_iff₀ mr]; nlinarith⟩
  have rp : 0 < radius m := by unfold radius; positivity
  have hp := cos_pos_of_mem_Ioo (show π/m ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [show 0 < π/m by positivity],by rw [div_lt_iff₀ mr]; nlinarith⟩)
  rintro ⟨x,y⟩ hx
  let z : ℂ := ⟨x,y⟩
  have e : (x,y) = ray z.arg ‖z‖ := by
    rw [ray,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  change DiskCover.sq (x,y) ≤ 1 at hx
  rw [e,energy] at hx
  rw [e]
  by_cases small : ‖z‖ ≤ radius m
  · refine ⟨⟨m,by omega⟩,?_⟩
    simp only [sites,ite_true,d,sub_zero]
    change DiskCover.sq _ ≤ _
    rw [energy]
    exact pow_le_pow_left₀ (norm_nonneg _) small 2
  obtain ⟨i,hi,k⟩ := sector_bound hm z.arg
  refine ⟨i,?_⟩
  rw [sites,ite_eq_right hi,cosine]
  have u : ‖z‖ ≤ 1 := by nlinarith
  have f : 4*radius m*cos (π/m)^2 = 1+radius m := by
    have a : (1+2*cos (2*π/m))*radius m = 1 := by unfold radius; field_simp
    rw [show 2*π/(m:ℝ)=2*(π/m) by ring,cos_two_mul] at a
    linarith
  calc
    _ ≤ ‖z‖^2 + (2*radius m*cos (π/m))^2 - 2*‖z‖*(2*radius m*cos (π/m))*cos (π/m) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left k (by positivity)) _
    _ = (radius m)^2 + (‖z‖-radius m)*(‖z‖-1) := by linear_combination (radius m-‖z‖)*f
    _ ≤ _ := le_of_sub_nonpos (by
      rw [add_sub_cancel_left]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_of_not_ge small)) (sub_nonpos.mpr u))

#print axioms upper
end DiskCover.Polygon
