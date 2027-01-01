import Equality
import Local24
/- The energy conversion below is adapted from matrixfang, Local24 (MIT). -/
namespace Cover24
open DiskCover Independent24 Finset
noncomputable section
set_option maxHeartbeats 6000000
theorem equalityFrame (Y : Frame) (pin : Y 57 = X 57)
    (unit : ∀ j, DiskCover.sq (arc Y j) = 1)
    (near : ∀ j, d (arc X j) (arc Y j) ≤ (6/125:ℝ)^2)
    (weak : ∀ i, DiskCover.sq (vec Y i) ≤ solution 114) :
    ∀ i : Fin 58, Y i.val = X i.val := by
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

  have total : ∑ j, radial j < 59/1000 := by
    have cap : ∑ j, (ceilRad j:ℝ) = 52660 := by
      norm_num [Fin.sum_univ_succ,ceilRad]
    calc
      _ ≤ ∑ j, (ceilRad j:ℝ)/1000000 := sum_le_sum fun j _ => (radial_range j).2
      _ < _ := by simp only [div_eq_mul_inv,← sum_mul,cap]; norm_num
  have locked : ∀ i, v i = 0 := by
    apply Stress.equalityRods (fun i => lt_of_lt_of_le (by norm_num [Stress.budget]) (weight_min i))
      (fun j => (radial_range j).1) total bal psd
    · intro j; rw [show arc X j + u j = arc Y j by unfold u; abel,unit,activeA]
    · intro j; unfold u; rw [distChange]; exact near j
    · intro i; rw [show vec X i + v i = vec Y i by unfold v; abel,activeR]; exact weak i
  have along (i : Fin 90) : Y (ends i).1 - Y (ends i).2 = X (ends i).1 - X (ends i).2 :=
    sub_eq_zero.mp (locked i)
  have fwd (i : Fin 90) (h : Y (ends i).2 = X (ends i).2) : Y (ends i).1 = X (ends i).1 := by
    have k := along i
    rw [h] at k
    exact sub_left_inj.mp k
  have rev (i : Fin 90) (h : Y (ends i).1 = X (ends i).1) : Y (ends i).2 = X (ends i).2 := by
    have k := along i
    rw [h] at k
    exact sub_right_inj.mp k
  have h57 := pin
  have h7 : Y 7 = X 7 := rev 16 h57
  have h8 : Y 8 = X 8 := rev 17 h57
  have h31 : Y 31 = X 31 := fwd 18 h8
  have h9 : Y 9 = X 9 := rev 19 h31
  have h32 : Y 32 = X 32 := fwd 20 h9
  have h10 : Y 10 = X 10 := rev 21 h32
  have h33 : Y 33 = X 33 := fwd 22 h10
  have h11 : Y 11 = X 11 := rev 23 h33
  have h34 : Y 34 = X 34 := fwd 24 h11
  have h12 : Y 12 = X 12 := rev 25 h34
  have h35 : Y 35 = X 35 := fwd 26 h12
  have h13 : Y 13 = X 13 := rev 27 h35
  have h36 : Y 36 = X 36 := fwd 28 h13
  have h14 : Y 14 = X 14 := rev 29 h36
  have h38 : Y 38 = X 38 := fwd 34 h14
  have h15 : Y 15 = X 15 := rev 35 h38
  have h40 : Y 40 = X 40 := fwd 40 h15
  have h16 : Y 16 = X 16 := rev 41 h40
  have h41 : Y 41 = X 41 := fwd 43 h16
  have h17 : Y 17 = X 17 := rev 44 h41
  have h42 : Y 42 = X 42 := fwd 47 h17
  have h43 : Y 43 = X 43 := fwd 49 h17
  have h18 : Y 18 = X 18 := rev 50 h43
  have h44 : Y 44 = X 44 := fwd 52 h7
  have h45 : Y 45 = X 45 := fwd 54 h8
  have h19 : Y 19 = X 19 := rev 56 h45
  have h46 : Y 46 = X 46 := fwd 57 h10
  have h20 : Y 20 = X 20 := rev 59 h46
  have h47 : Y 47 = X 47 := fwd 60 h10
  have h48 : Y 48 = X 48 := fwd 63 h12
  have h21 : Y 21 = X 21 := rev 65 h48
  have h49 : Y 49 = X 49 := fwd 66 h13
  have h50 : Y 50 = X 50 := fwd 69 h14
  have h51 : Y 51 = X 51 := fwd 72 h15
  have h22 : Y 22 = X 22 := rev 74 h51
  have h52 : Y 52 = X 52 := fwd 75 h15
  have h53 : Y 53 = X 53 := fwd 78 h16
  have h54 : Y 54 = X 54 := fwd 81 h17
  have h55 : Y 55 = X 55 := fwd 84 h19
  have h56 : Y 56 = X 56 := fwd 87 h20
  have h24 : Y 24 = X 24 := fwd 3 h14
  have h30 : Y 30 = X 30 := fwd 15 h7
  have h37 : Y 37 = X 37 := fwd 32 h15
  have h0 : Y 0 = X 0 := rev 33 h38
  have h39 : Y 39 = X 39 := fwd 38 h16
  have h1 : Y 1 = X 1 := rev 39 h40
  have h3 : Y 3 = X 3 := rev 42 h41
  have h4 : Y 4 = X 4 := rev 45 h42
  have h5 : Y 5 = X 5 := rev 46 h42
  have h6 : Y 6 = X 6 := rev 51 h44
  have h23 : Y 23 = X 23 := fwd 0 h0
  have h25 : Y 25 = X 25 := fwd 4 h1
  have h2 : Y 2 = X 2 := rev 5 h25
  have h26 : Y 26 = X 26 := fwd 6 h2
  have h27 : Y 27 = X 27 := fwd 8 h3
  have h28 : Y 28 = X 28 := fwd 10 h4
  have h29 : Y 29 = X 29 := fwd 12 h5
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
  · exact h29
  · exact h30
  · exact h31
  · exact h32
  · exact h33
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39
  · exact h40
  · exact h41
  · exact h42
  · exact h43
  · exact h44
  · exact h45
  · exact h46
  · exact h47
  · exact h48
  · exact h49
  · exact h50
  · exact h51
  · exact h52
  · exact h53
  · exact h54
  · exact h55
  · exact h56
  · exact h57

#print axioms equalityFrame
end
end Cover24
