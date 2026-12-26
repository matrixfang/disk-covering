import DiskCovering.N21.Lower.Rival21
import DiskCovering.N21.Lower.Balance21
import DiskCovering.N21.Lower.Stiff21

namespace Cover21
open DiskCover Finset

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem noRival {Y : Frame} (r : Rival Y) : False := by
  have boundary (j : Fin 12) :
      loss (arc X j) (arc Y j) = d (arc X j) (arc Y j) := by
    rw [loss_eq,activeA,r.unit,add_sub_cancel_right]
  have decrease (i : Fin 68) :
      d (vec X i) (vec Y i) < loss (vec X i) (vec Y i) := by
    rw [loss_eq,activeR]
    linarith only [r.less i]
  have pos (i : Fin 68) : 0 ≤ loss (vec X i) (vec Y i) :=
    le_trans (by unfold d; positivity) (decrease i).le
  have close (j : Fin 12) : 0 ≤ loss (arc X j) (arc Y j) ∧
      loss (arc X j) (arc Y j) ≤ 1/400 := by
    rw [boundary]
    exact ⟨by unfold d; positivity,r.near j⟩
  apply stress21 (Q:=∑ i, weight i*d (vec X i) (vec Y i)) pos close (equilibrium Y r.fixed)
  · apply sum_lt_sum_of_nonempty univ_nonempty
    exact fun i _ => mul_lt_mul_of_pos_left (decrease i) (by linarith [weight_min i])
  simpa only [boundary] using stiff21 Y r.fixed

theorem noNear : ¬ NearCase (solution 92) := by
  intro h
  obtain ⟨Y,r⟩ := competitor h
  exact noRival r

theorem optimum :
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Layout 21, Covers c (r^2)} candidate :=
  sufficientNear noNear

theorem minimum_eq : TwentyOne.R = candidate :=
  TwentyOne.attained.unique optimum

#print axioms noRival
#print axioms noNear
#print axioms optimum
#print axioms minimum_eq
end Cover21
