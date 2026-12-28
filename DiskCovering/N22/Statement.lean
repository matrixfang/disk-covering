import DiskCovering.N22.Upper.Grid
import DiskCovering.Spec
import DiskCovering.N22.Optimal22

/-! Exact and P87 formulations for the continuous 22-disk covering problem. -/

namespace Cover22
open DiskCover.TwentyTwo
open Real Disk8.Wheel
set_option maxRecDepth 16000

set_option maxHeartbeats 3000000 in
private theorem isolate_cosine :
    (124697960371746706105000976800847962126454946179280421073109887819370 : ℝ) / 10^68 ≤ a ∧
    a ≤ (124697960371746706105000976800847962126454946179280421073109887819371 : ℝ) / 10^68 := by
  have p : 1 < a := by linarith [abounds.1]
  have mono (x : ℝ) (h : 1 ≤ x) : 0 < a^2 + (x+1)*a + x^2 + x - 2 := by
    nlinarith [sq_nonneg (a-1),sq_nonneg (x-1)]
  constructor
  · by_contra! h
    have k := mul_pos (sub_pos.mpr h) (mono ((124697960371746706105000976800847962126454946179280421073109887819370 : ℝ)/10^68) (by norm_num))
    linarith only [cubic,k]
  · by_contra! h
    have k := mul_pos (sub_pos.mpr h) (mono ((124697960371746706105000976800847962126454946179280421073109887819371 : ℝ)/10^68) (by norm_num))
    linarith only [cubic,k]

/- The scale of the unit covering disks, isolated via the cubic for 2 cos (2π/7). -/
set_option maxHeartbeats 3000000 in
theorem score_interval :
    (3948644563198813004697495956820417941011918160730850594872867 : ℝ) / 10^60 < candidate⁻¹ ∧
    candidate⁻¹ < (3948644563198813004697495956820417941011918160730850594872868 : ℝ) / 10^60 := by
  have c : a = 2*(2*cos (π/7)^2-1) := by
    unfold a tau h
    rw [cos_two_mul]
  have formula : candidate⁻¹ = √(5+6*a+2*a^2) := by
    unfold candidate
    rw [one_div,inv_inv,c]
    ring_nf
  rw [formula]
  obtain ⟨lo, hi⟩ := isolate_cosine
  have ap : 0 ≤ a := by linarith [abounds.1]
  have ls := pow_le_pow_left₀ (by norm_num) lo 2
  have hs := pow_le_pow_left₀ ap hi 2
  constructor
  · apply Real.lt_sqrt_of_sq_lt
    linarith only [lo,ls]
  · apply (Real.sqrt_lt (by positivity) (by positivity)).2
    linarith only [hi,hs]

set_option maxHeartbeats 3000000 in
theorem interval :
    (253251459835092358077649055387843359594568644621451609304243 : ℝ) / 10^60 < candidate ∧
    candidate < (253251459835092358077649055387843359594568644621451609304244 : ℝ) / 10^60 := by
  obtain ⟨lo, hi⟩ := score_interval
  have p : 0 < candidate := inv_pos.mp (lt_trans (by positivity) lo)
  have eq := mul_inv_cancel₀ p.ne'
  constructor
  · linarith only [eq, mul_lt_mul_of_pos_left hi p]
  · linarith only [eq, mul_lt_mul_of_pos_left lo p]

theorem global22 :
    ∃ r : ℝ,
    (253251459835092358077649055387843359594568644621451609304243 : ℝ) / 10^60 < r ∧
    r < (253251459835092358077649055387843359594568644621451609304244 : ℝ) / 10^60 ∧
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 22 → ℝ × ℝ,
        ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
          ∃ i : Fin 22, (p.1-(c i).1)^2 + (p.2-(c i).2)^2 ≤ r^2} r :=
  ⟨candidate, interval.1, interval.2, optimal22⟩

theorem global22_metric :
    ∃ r : ℝ,
    (253251459835092358077649055387843359594568644621451609304243 : ℝ) / 10^60 < r ∧
    r < (253251459835092358077649055387843359594568644621451609304244 : ℝ) / 10^60 ∧
    IsLeast (DiskCovering.FeasibleRadii 22) r := by
  rw [← DiskCovering.feasibleRadiiSq_eq_metric]
  exact global22

theorem covering_construction22 :
    (253251459835092358077649055387843359594568644621451609304243 : ℝ) / 10^60 < candidate ∧
    candidate < (253251459835092358077649055387843359594568644621451609304244 : ℝ) / 10^60 ∧
    ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
      ∃ i : Fin 22, (p.1-(ring22 i).1)^2 + (p.2-(ring22 i).2)^2 ≤ candidate^2 :=
  ⟨interval.1, interval.2, exactUpper⟩

theorem lower_bound22 :
    ∀ (r : ℝ) (c : Fin 22 → ℝ × ℝ), 0 ≤ r →
    (∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
      ∃ i : Fin 22, (p.1-(c i).1)^2 + (p.2-(c i).2)^2 ≤ r^2) →
    candidate ≤ r ∧ (253251459835092358077649055387843359594568644621451609304243 : ℝ) / 10^60 < r := by
  intro r c hr hc
  have h := lowerSharp22 (c := c) hr hc
  exact ⟨h, lt_of_lt_of_le interval.1 h⟩

theorem global22_arena :
    ∃ r : ℝ,
    (253251459835092358077649055387843359594568644621451609304243 : ℝ) / 10^60 < r ∧
    r < (253251459835092358077649055387843359594568644621451609304244 : ℝ) / 10^60 ∧
    IsLeast (DiskCovering.FeasibleRadiiArena 22) r := by
  rw [DiskCovering.feasibleRadiiArena_eq_sq]
  exact global22

theorem global22_max_disc :
    ∃ R : ℝ,
    (3948644563198813004697495956820417941011918160730850594872867 : ℝ) / 10^60 < R ∧
    R < (3948644563198813004697495956820417941011918160730850594872868 : ℝ) / 10^60 ∧
    IsGreatest (DiskCovering.CoverableRadiiUnitDisks 22) R := by
  have pos : 0 < candidate := lt_trans (by positivity) interval.1
  exact ⟨candidate⁻¹, score_interval.1, score_interval.2,
    DiskCovering.isGreatest_coverableRadiiUnitDisks_of_isLeast (n := 22) pos optimal22⟩

theorem exact22 :
    IsLeast (DiskCovering.FeasibleRadii 22) (1 / √(32*cos (π/7)^4 - 8*cos (π/7)^2 + 1)) := by
  rw [← DiskCovering.feasibleRadiiSq_eq_metric, ← value22]
  exact attained

end Cover22

namespace DiskCovering.N22
open Real DiskCover.TwentyTwo
set_option maxRecDepth 16000

theorem global :
    ∃ r : ℝ,
    (253251459835092358077649055387843359594568644621451609304243 : ℝ) / 10^60 < r ∧
    r < (253251459835092358077649055387843359594568644621451609304244 : ℝ) / 10^60 ∧
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 22 → ℝ × ℝ,
        ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
          ∃ i : Fin 22, (p.1-(c i).1)^2 + (p.2-(c i).2)^2 ≤ r^2} r :=
  Cover22.global22

theorem global_metric :
    ∃ r : ℝ,
    (253251459835092358077649055387843359594568644621451609304243 : ℝ) / 10^60 < r ∧
    r < (253251459835092358077649055387843359594568644621451609304244 : ℝ) / 10^60 ∧
    IsLeast (DiskCovering.FeasibleRadii 22) r :=
  Cover22.global22_metric

theorem covering_construction :
    (253251459835092358077649055387843359594568644621451609304243 : ℝ) / 10^60 < candidate ∧
    candidate < (253251459835092358077649055387843359594568644621451609304244 : ℝ) / 10^60 ∧
    ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
      ∃ i : Fin 22, (p.1-(ring22 i).1)^2 + (p.2-(ring22 i).2)^2 ≤ candidate^2 :=
  Cover22.covering_construction22

theorem lower_bound :
    ∀ (r : ℝ) (c : Fin 22 → ℝ × ℝ), 0 ≤ r →
    (∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
      ∃ i : Fin 22, (p.1-(c i).1)^2 + (p.2-(c i).2)^2 ≤ r^2) →
    candidate ≤ r ∧ (253251459835092358077649055387843359594568644621451609304243 : ℝ) / 10^60 < r :=
  Cover22.lower_bound22

theorem global_arena :
    ∃ r : ℝ,
    (253251459835092358077649055387843359594568644621451609304243 : ℝ) / 10^60 < r ∧
    r < (253251459835092358077649055387843359594568644621451609304244 : ℝ) / 10^60 ∧
    IsLeast (DiskCovering.FeasibleRadiiArena 22) r :=
  Cover22.global22_arena

theorem global_max_disc :
    ∃ R : ℝ,
    (3948644563198813004697495956820417941011918160730850594872867 : ℝ) / 10^60 < R ∧
    R < (3948644563198813004697495956820417941011918160730850594872868 : ℝ) / 10^60 ∧
    IsGreatest (DiskCovering.CoverableRadiiUnitDisks 22) R :=
  Cover22.global22_max_disc

theorem exact :
    IsLeast (DiskCovering.FeasibleRadii 22) (1 / √(32*cos (π/7)^4 - 8*cos (π/7)^2 + 1)) :=
  Cover22.exact22

end DiskCovering.N22

namespace DiskCovering.N22
open DiskCover.TwentyTwo DiskCover.Rational
set_option maxRecDepth 16000

/-- The actual P87 coordinates after translating from the origin to (1,1). -/
noncomputable def arenaCenters (i : Fin 22) : ℝ × ℝ :=
  let p := lift (Grid.centers i)
  (p.1 + 1, p.2 + 1)

theorem grid_covering :
    ∀ p : ℝ × ℝ, (p.1-1)^2 + (p.2-1)^2 ≤ 1 →
      ∃ i : Fin 22, (p.1-(arenaCenters i).1)^2 + (p.2-(arenaCenters i).2)^2 ≤
        ((253251460 : ℝ) / 10^9)^2 := by
  intro p hp
  obtain ⟨i, hi⟩ := Grid.covers (p.1-1, p.2-1) hp
  refine ⟨i, ?_⟩
  simp only [DiskCover.d, Function.comp_apply, Grid.radius] at hi
  push_cast at hi
  unfold arenaCenters
  dsimp only
  linarith

/-- Minimum radius in billionths, even allowing unrestricted real centers. -/
theorem grid_minimum :
    IsLeast {k : ℕ | (k : ℝ) / 10^9 ∈ FeasibleRadiiArena 22} 253251460 := by
  constructor
  · change ((253251460 : ℕ) : ℝ) / 10^9 ∈ FeasibleRadiiArena 22
    push_cast
    exact ⟨by positivity, arenaCenters, grid_covering⟩
  · intro k hk
    change (k : ℝ) / 10^9 ∈ FeasibleRadiiArena 22 at hk
    rw [feasibleRadiiArena_eq_sq] at hk
    have least : IsLeast (FeasibleRadiiSq 22) candidate := optimal22
    have low := lt_of_lt_of_le Cover22.interval.1 (least.2 hk)
    by_contra! h
    have upper : (k : ℝ) ≤ 253251459 := by
      exact_mod_cast (show k ≤ 253251459 by omega)
    linarith only [low, upper]

end DiskCovering.N22

namespace DiskCovering.N22
open Real DiskCover.TwentyTwo

/-- Two optimal covers differ only by a permutation and a rotation about the origin. -/
theorem congruent {c z : Fin 22 → ℝ × ℝ}
    (hc : ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
      ∃ i : Fin 22, (p.1-(c i).1)^2 + (p.2-(c i).2)^2 ≤ candidate^2)
    (hz : ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
      ∃ i : Fin 22, (p.1-(z i).1)^2 + (p.2-(z i).2)^2 ≤ candidate^2) :
    ∃ (σ : Equiv.Perm (Fin 22)) (t : ℝ), ∀ i,
      z (σ i) = ((c i).1*cos t - (c i).2*sin t, (c i).1*sin t + (c i).2*cos t) :=
  Direct.congruent22 hc hz

/-- Any cover at or below the optimal squared radius attains equality and is
a rotated, relabelled copy of the explicit sevenfold construction. -/
theorem unique (c : Fin 22 → ℝ × ℝ) (s : ℝ)
    (hc : ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
      ∃ i : Fin 22, (p.1-(c i).1)^2 + (p.2-(c i).2)^2 ≤ s)
    (le : s ≤ candidate^2) :
    s = candidate^2 ∧ ∃ (σ : Equiv.Perm (Fin 22)) (t : ℝ), ∀ i,
      c (σ i) = ((ring22 i).1*cos t - (ring22 i).2*sin t,
                 (ring22 i).1*sin t + (ring22 i).2*cos t) := by
  have eq := (Direct.unique22.2 c s hc le).1
  rw [eq] at hc
  exact ⟨eq, congruent exactUpper hc⟩

end DiskCovering.N22
