import Stress24
/- An equality version of the corrected energy argument.
   Adapted from matrixfang (MIT, see LICENSE in this directory). -/
namespace DiskCover.Independent24.Stress
open Finset
noncomputable section
variable {E B : Type} [Fintype E] [Fintype B]
theorem equalityRods {w : E → ℝ} {l : B → ℝ} {a v : E → P} {p u : B → P}
    (pos : ∀ i, 4*budget < w i)
    (loads : ∀ j, 0 ≤ l j) (total : ∑ j, l j < 59/1000)
    (balance : (∑ i, w i * loss (a i) (v i)) = ∑ j, l j * sq (u j))
    (psd : 0 ≤ energy w l a v p u)
    (onCircle : ∀ j, sq (p j + u j) = sq (p j))
    (small : ∀ j, sq (u j) ≤ (6/125:ℝ)^2)
    (weak : ∀ i, sq (a i + v i) ≤ sq (a i)) : ∀ i, v i = 0 := by
  have bound : (∑ i, w i * loss (a i) (v i)) < budget := by
    rw [balance]
    calc
      _ ≤ ∑ j, l j * (6/125:ℝ)^2 :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (small j) (loads j)
      _ < _ := by
        rw [← sum_mul]
        exact mul_lt_mul_of_pos_right total (by norm_num)
  have nn (i : E) : 0 ≤ sq (v i) := by unfold sq; positivity
  have hL (i : E) : sq (v i) ≤ loss (a i) (v i) := by
    have h := weak i
    rw [expansion] at h
    linarith
  have cap (i : E) : w i * loss (a i) (v i) < budget := by
    apply lt_of_le_of_lt _ bound
    apply single_le_sum (f := fun j => w j * loss (a j) (v j)) _ (mem_univ i)
    intro j _
    exact mul_nonneg (le_trans (by norm_num [budget]) (pos j).le) ((nn j).trans (hL j))
  have gap (i : E) :
      rod (w i) (a i) (v i) ≤ w i * loss (a i) (v i) := by
    unfold rod
    nlinarith only [mul_le_mul_of_nonneg_right (cap i).le ((nn i).trans (hL i)),
      mul_le_mul_of_nonneg_left (hL i) (sub_nonneg.mpr (pos i).le)]
  intro k
  by_contra hv
  have hpos : 0 < sq (v k) := by
    by_contra! h
    apply hv
    unfold sq at h
    ext
    · change (v k).1 = 0
      nlinarith [sq_nonneg (v k).2]
    · change (v k).2 = 0
      nlinarith [sq_nonneg (v k).1]
  have lt : rod (w k) (a k) (v k) < w k * loss (a k) (v k) := by
    unfold rod
    nlinarith only [mul_lt_mul_of_pos_right (cap k) (hpos.trans_le (hL k)),
      mul_le_mul_of_nonneg_left (hL k) (sub_nonneg.mpr (pos k).le)]
  have e : (∑ i, rod (w i) (a i) (v i)) < ∑ i, w i * loss (a i) (v i) :=
    sum_lt_sum (fun i _ => gap i) ⟨k, mem_univ k, lt⟩
  have b : (∑ j, rim (p j) (u j) (l j)) ≤ ∑ j, -(l j * sq (u j)) :=
    sum_le_sum fun j _ => rimGap _ (onCircle j) (small j)
  rw [sum_neg_distrib] at b
  unfold energy at psd
  linarith
#print axioms equalityRods
end
end DiskCover.Independent24.Stress
