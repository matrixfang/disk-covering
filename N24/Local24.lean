import Balance24
import Stiff24

namespace Cover24
open DiskCover Independent24 Finset
noncomputable section

theorem distChange (p q : P) : DiskCover.sq (q-p) = d p q := by
  simp [DiskCover.sq,d]; ring

theorem noNearer (Y : Frame) (pin : Y 57 = X 57)
    (unit : ∀ j, DiskCover.sq (arc Y j) = 1)
    (near : ∀ j, d (arc X j) (arc Y j) ≤ (6/125:ℝ)^2)
    (less : ∀ i, DiskCover.sq (vec Y i) < solution 114) : False := by
  let v := fun i => vec Y i - vec X i
  let u := fun j => arc Y j - arc X j
  have bal : (∑ i, weight i * Stress.loss (vec X i) (v i)) =
      ∑ j, radial j * DiskCover.sq (u j) := by
    refine (equilibrium Y pin).trans ?_
    apply sum_congr rfl
    intro j _
    rw [loss_eq,activeA,unit,distChange]
    ring
  have h := positive Y pin
  have e (i : Fin 90) : energy (weight i-4*Stress.budget) (16*weight i) (vec X i) (vec Y i) =
      10^10 * Stress.rod (weight i) (vec X i) (v i) := by
    unfold energy Stress.rod v
    rw [distChange]
    unfold loss Stress.loss Stress.dot DiskCover.dot
    ring
  have b (j : Fin 14) : energy (-(radial j+(6/125:ℝ)^2/40)) (1/10) (arc X j) (arc Y j) =
      10^10 * Stress.rim (arc X j) (u j) (radial j) := by
    unfold energy Stress.rim u
    rw [distChange]
    unfold loss Stress.dot DiskCover.dot
    ring
  simp only [e,b,← mul_sum,← mul_add] at h
  have psd : 0 ≤ Stress.energy weight radial (vec X) v (arc X) u :=
    nonneg_of_mul_nonneg_right h (by norm_num : (0:ℝ) < 10^10)
  apply Stress.exclude (fun i => lt_of_lt_of_le (by norm_num [Stress.budget]) (weight_min i))
    (fun j => (radial_range j).1) budget24 bal psd
  · intro j; rw [show arc X j + u j = arc Y j by unfold u; abel,unit,activeA]
  · intro j; unfold u; rw [distChange]; exact near j
  · intro i; rw [show vec X i + v i = vec Y i by unfold v; abel,activeR]; exact less i
end
end Cover24
