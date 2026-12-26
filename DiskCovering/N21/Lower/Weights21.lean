import DiskCovering.N21.Exact.Candidate21
import DiskCovering.Optimization.FiniteStress
namespace Cover21
noncomputable section
open DiskCover Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def wi (i : Fin 68) : Fin 173 := ⟨93+i.val,by omega⟩
def li (i : Fin 12) : Fin 173 := ⟨161+i.val,by omega⟩
def weight (i : Fin 68) := solution (wi i)
def radial (i : Fin 12) := solution (li i)
def ceilRad (i : Fin 12) : ℤ :=
  ([3420,6235,3705,5846,5839,4912,4912,3705,5846,6235,3420,5839] : List ℤ)[i.val]?.getD 0

theorem weight_min (i : Fin 68) : 1/200 ≤ weight i := by
  have check : ∀ j : Fin 68, 501*10^83 ≤ numerator (wi j) := by decide +kernel
  have lo : (501:ℝ)*10^83 ≤ numerator (wi i) := by exact_mod_cast check i
  have h := (abs_le.mp (root.1 (wi i))).1
  unfold weight mid at *
  linarith

theorem radial_range (i : Fin 12) : 0 ≤ radial i ∧ radial i ≤ ceilRad i / 1000000 := by
  have check : ∀ j : Fin 12, 10^80 ≤ numerator (li j) ∧
      numerator (li j)+10^70 ≤ ceilRad j * 10^82 := by decide +kernel
  have lo : (10:ℝ)^80 ≤ numerator (li i) := by exact_mod_cast (check i).1
  have hi : (numerator (li i):ℝ)+10^70 ≤ ceilRad i * 10^82 := by exact_mod_cast (check i).2
  have h := abs_le.mp (root.1 (li i))
  unfold radial mid at *
  constructor <;> linarith

theorem budget21 (i : Fin 68) : ∑ j, radial j ≤ 12*weight i := by
  have total : ∑ j, (ceilRad j:ℝ) = 59914 := by
    norm_num [Fin.sum_univ_succ,ceilRad]
  calc
    _ ≤ ∑ j, (ceilRad j:ℝ)/1000000 := sum_le_sum fun j _ => (radial_range j).2
    _ ≤ _ := by simp only [div_eq_mul_inv,← sum_mul,total]; linarith [weight_min i]

theorem stress21 {u : Fin 68 → ℝ} {v : Fin 12 → ℝ} {Q : ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1/400)
    (balance : ∑ i, weight i*u i = ∑ j, radial j*v j)
    (drop : Q < ∑ i, weight i*u i)
    (rigid : 111/100 * (∑ j, radial j*v j) ≤ Q +
      3*(∑ i, weight i*u i^2) + 8*(∑ j, radial j*v j^2)) : False :=
  FiniteStress.reject (fun i => by linarith [weight_min i]) (fun j => (radial_range j).1)
    hu hv (fun i _ => budget21 i) (by norm_num) (by norm_num) (by norm_num)
    FiniteStress.radius21 balance drop rigid

#print axioms budget21
#print axioms stress21
end
end Cover21
