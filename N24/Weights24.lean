import Candidate24
import Stress24
namespace Cover24
noncomputable section
open DiskCover Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def wi (i : Fin 90) : Fin 219 := ⟨115+i.val,by omega⟩
def li (i : Fin 14) : Fin 219 := ⟨205+i.val,by omega⟩
def weight (i : Fin 90) := solution (wi i)
def radial (i : Fin 14) := solution (li i)
def ceilRad (i : Fin 14) : ℤ :=
  ([4288, 4288, 3454, 4468, 4351, 2498, 4976, 2295, 2295, 4976, 2498, 4351, 4468, 3454] : List ℤ)[i.val]?.getD 0

theorem weight_min (i : Fin 90) : 1/1000 ≤ weight i := by
  have check : ∀ j : Fin 90, 101*10^83 ≤ numerator (wi j) := by decide +kernel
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

theorem budget24 : ∑ j, radial j ≤ 59/1000 := by
  have total : ∑ j, (ceilRad j:ℝ) = 52660 := by
    norm_num [Fin.sum_univ_succ,ceilRad]
  calc
    _ ≤ ∑ j, (ceilRad j:ℝ)/1000000 := sum_le_sum fun j _ => (radial_range j).2
    _ ≤ _ := by simp only [div_eq_mul_inv,← sum_mul,total]; norm_num


end
end Cover24
