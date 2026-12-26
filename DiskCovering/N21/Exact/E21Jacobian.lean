import DiskCovering.N21.Exact.E21RootData
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Normed.Module.Basic

namespace Cover21.Newton
noncomputable section
open Finset
set_option maxRecDepth 4096

def evalR (x : Z) : Row → ℝ
  | [] => 0
  | (k,c)::r => ((c:ℝ) / 10^88) * x k + evalR x r

def J : Z →ₗ[ℝ] Z where
  toFun x i := evalR x (jac i)
  map_add' x z := by
    ext i
    change evalR (x+z) (jac i) = evalR x (jac i) + evalR z (jac i)
    induction jac i with
    | nil => simp [evalR]
    | cons a r ih => rcases a with ⟨k,c⟩; simp only [evalR,Pi.add_apply,ih]; ring
  map_smul' t x := by
    ext i
    change evalR (t • x) (jac i) = t * evalR x (jac i)
    induction jac i with
    | nil => simp [evalR]
    | cons a r ih => rcases a with ⟨k,c⟩; simp only [evalR,Pi.smul_apply,smul_eq_mul,ih]; ring

def col (j : I) : Z := fun k => (y k j : ℝ)/10^12
def Y : Z →ₗ[ℝ] Z where
  toFun w := ∑ j, w j • col j
  map_add' x z := by simp [add_smul,sum_add_distrib]
  map_smul' t x := by simp [smul_sum, mul_smul]

private theorem product (j : I) (r : Row) :
    evalR (col j) r = (evalZ j r : ℝ)/10^100 := by
  induction r with
  | nil => simp [evalR,evalZ]
  | cons a r ih =>
    rcases a with ⟨k,c⟩
    rw [evalR,evalZ,ih]
    simp only [col,Int.cast_add,Int.cast_mul]
    ring

private theorem int_bound (a : ℤ) (n : ℕ) (h : a.natAbs ≤ n) : |(a : ℝ)| ≤ n := by
  have he : |a| ≤ (n : ℤ) := by rw [abs_le]; constructor <;> omega
  exact_mod_cast he

theorem column_bounds (i j : I) :
    |J (col j) i - (if i = j then 1 else 0)| ≤ 1/10^6 ∧ |col j i| ≤ 50 := by
  have g := allgood i j
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at g
  constructor
  · have h := int_bound _ _ g.1
    change |evalR (col j) (jac i) - _| ≤ _
    rw [product]
    split <;> rename_i e <;> simp [e] at h ⊢ <;> rw [abs_le] <;>
      constructor <;> linarith only [abs_le.mp h]
  · have h := int_bound _ _ g.2
    norm_num at h
    unfold col
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h]

theorem coord (w : Z) (i : I) : |w i| ≤ ‖w‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm w i

private theorem sum_bound (w a : Z) {r : ℝ} (h : ∀ i, |a i| ≤ r) :
    |∑ j, w j * a j| ≤ 173 * (‖w‖ * r) := by
  apply (abs_sum_le_sum_abs _ _).trans
  have hb : ∀ i ∈ univ, |w i * a i| ≤ ‖w‖ * r := by
    intro i _
    rw [abs_mul]
    exact mul_le_mul (coord w i) (h i) (abs_nonneg _) (norm_nonneg _)
  simpa [I] using sum_le_card_nsmul _ _ _ hb

theorem Y_bound (w : Z) : ‖Y w‖ ≤ 9000 * ‖w‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  change |(∑ j, w j • col j) i| ≤ _
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply (sum_bound w (fun j => col j i) (fun j => (column_bounds i j).2)).trans
  linarith [norm_nonneg w]

theorem error_bound (w : Z) : ‖J (Y w) - w‖ ≤ ‖w‖ / 2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  change |(J (∑ j, w j • col j)) i - w i| ≤ _
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have h := sum_bound w (fun j => J (col j) i - (if i = j then 1 else 0))
    (fun j => (column_bounds i j).1)
  simp only [mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true] at h
  exact h.trans (by linarith [norm_nonneg w])

theorem coercive (x : Z) : ‖x‖ ≤ 18000 * ‖J x‖ := by
  have lower (w : Z) : ‖w‖ ≤ 2 * ‖J (Y w)‖ := by
    have h := norm_sub_le (J (Y w)) (J (Y w) - w)
    rw [sub_sub_cancel] at h
    linarith only [h,error_bound w]
  have inj : Function.Injective Y := by
    apply (injective_iff_map_eq_zero Y).mpr
    intro w hw
    have h := lower w
    simpa [hw] using h
  obtain ⟨w,rfl⟩ := LinearMap.surjective_of_injective inj x
  linarith only [lower w,Y_bound w]

theorem jac_bij : Function.Bijective J := by
  have h : Function.Injective J := by
    apply (injective_iff_map_eq_zero J).mpr
    intro x hx
    simpa [hx] using coercive x
  exact ⟨h,LinearMap.surjective_of_injective h⟩

#print axioms jac_bij
end
end Cover21.Newton
