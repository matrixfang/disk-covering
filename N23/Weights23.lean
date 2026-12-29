import Candidate23
import Stress23
namespace Cover23
noncomputable section
open DiskCover Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def wi (i : Fin 99) : Fin 234 := ⟨121+i.val,by omega⟩
def li (i : Fin 14) : Fin 234 := ⟨220+i.val,by omega⟩
def weight (i : Fin 99) := solution (wi i)
def radial (i : Fin 14) := solution (li i)
def ceilRad (i : Fin 14) : ℤ :=
  ([2988, 724, 2988, 6614, 3669, 5291, 3856, 4071, 4391, 4391, 4071, 3856, 5291, 3669] : List ℤ)[i.val]?.getD 0

theorem weight_min (i : Fin 99) : 1/1000 ≤ weight i := by
  have check : ∀ j : Fin 99, 101*10^83 ≤ numerator (wi j) := by decide +kernel
  have lo : (101:ℝ)*10^83 ≤ numerator (wi i) := by exact_mod_cast check i
  have h := (abs_le.mp (root.1 (wi i))).1
  unfold weight mid at *
  linarith

theorem radial_range (i : Fin 14) : 0 ≤ radial i ∧ radial i ≤ ceilRad i / 1000000 := by
  have check : ∀ j : Fin 14, 10^80 ≤ numerator (li j) ∧
      numerator (li j)+10^70 ≤ ceilRad j * 10^82 := by decide +kernel
  have lo : (10:ℝ)^80 ≤ numerator (li i) := by exact_mod_cast (check i).1
  have hi : (numerator (li i):ℝ)+10^70 ≤ ceilRad i * 10^82 := by exact_mod_cast (check i).2
  have h := abs_le.mp (root.1 (li i))
  unfold radial mid at *
  constructor <;> linarith

theorem budget23 : ∑ j, radial j ≤ 59/1000 := by
  have total : ∑ j, (ceilRad j:ℝ) = 55870 := by
    norm_num [Fin.sum_univ_succ,ceilRad]
  calc
    _ ≤ ∑ j, (ceilRad j:ℝ)/1000000 := sum_le_sum fun j _ => (radial_range j).2
    _ ≤ _ := by simp only [div_eq_mul_inv,← sum_mul,total]; norm_num


end
end Cover23
