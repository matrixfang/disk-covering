import DiskCovering.Spec
import DiskCovering.N21.Optimal

namespace Cover21
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-- Closed unit disk, arbitrary placements, and the isolated optimal radius.
All distances in the predicate are squared. -/
theorem global21 :
    ∃ R : ℝ,
      (262845072403584580653861950178999493509063772851358688245421 : ℝ) / 10^60 < R ∧
      R < (262845072403584580653861950178999493509063772851358688245422 : ℝ) / 10^60 ∧
      IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 21 → ℝ × ℝ,
        ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
          ∃ i, (p.1-(c i).1)^2 + (p.2-(c i).2)^2 ≤ r^2} R :=
  ⟨candidate, interval.1, interval.2, optimum⟩

/-- Canonical `Metric.closedBall` formulation on `EuclideanSpace ℝ (Fin 2)` for $n = 21$. -/
theorem global21_metric :
    ∃ R : ℝ,
      (262845072403584580653861950178999493509063772851358688245421 : ℝ) / 10^60 < R ∧
      R < (262845072403584580653861950178999493509063772851358688245422 : ℝ) / 10^60 ∧
      IsLeast (DiskCovering.FeasibleRadii 21) R := by
  obtain ⟨R, hlo, hhi, hleast⟩ := global21
  exact ⟨R, hlo, hhi, DiskCovering.feasibleRadiiSq_eq_metric 21 ▸ hleast⟩

/-- Explicit P87 $n = 21$ covering construction (upper bound):
the 21 centers `centers solution` (20 active KKT centers isolated in `E21Root.lean` plus
disk 14 at `(44/100, 0)` in `Coords21.lean`) cover the closed unit disk at radius `candidate`
(verified in `Realized21.lean`). -/
theorem covering_construction21 :
    (262845072403584580653861950178999493509063772851358688245421 : ℝ) / 10^60 < candidate ∧
    candidate < (262845072403584580653861950178999493509063772851358688245422 : ℝ) / 10^60 ∧
    ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
      ∃ i : Fin 21,
        (p.1 - (centers solution i).1)^2 + (p.2 - (centers solution i).2)^2 ≤ candidate^2 :=
  ⟨interval.1, interval.2, realized⟩

/-- Explicit P87 $n = 21$ universal lower bound:
for any non-negative radius $r$ and any 21 centers $c : \text{Fin } 21 \to \mathbb{R}^2$ whose
closed disks of radius $r$ cover the closed unit disk, $r \ge \text{candidate}$ (from topological
reduction in `Goal21.lean` and positive-stress rigidity in `Optimal.lean`). -/
theorem lower_bound21 :
    ∀ (r : ℝ) (c : Fin 21 → ℝ × ℝ),
      0 ≤ r →
      (∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
        ∃ i : Fin 21, (p.1 - (c i).1)^2 + (p.2 - (c i).2)^2 ≤ r^2) →
      candidate ≤ r ∧
      (262845072403584580653861950178999493509063772851358688245421 : ℝ) / 10^60 < r :=
  fun _ c hr hc =>
    let hle := optimum.2 ⟨hr, c, hc⟩
    ⟨hle, lt_of_lt_of_le interval.1 hle⟩

/-- MinMax Arena P87 `[0, 2]^2` container convention: minimum covering radius for the closed
unit disk centered at $(1, 1)$, $\{p \in \mathbb{R}^2 : (p_1 - 1)^2 + (p_2 - 1)^2 \le 1\}$. -/
theorem global21_arena :
    ∃ R : ℝ,
      (262845072403584580653861950178999493509063772851358688245421 : ℝ) / 10^60 < R ∧
      R < (262845072403584580653861950178999493509063772851358688245422 : ℝ) / 10^60 ∧
      IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 21 → ℝ × ℝ,
        ∀ p : ℝ × ℝ, (p.1 - 1)^2 + (p.2 - 1)^2 ≤ 1 →
          ∃ i : Fin 21, (p.1 - (c i).1)^2 + (p.2 - (c i).2)^2 ≤ r^2} R := by
  obtain ⟨R, hlo, hhi, hleast⟩ := global21
  refine ⟨R, hlo, hhi, ?_⟩
  change IsLeast (DiskCovering.FeasibleRadiiArena 21) R
  rw [DiskCovering.feasibleRadiiArena_eq_sq]
  exact hleast

/-- MinMax Arena P87 reciprocal score convention: maximum radius $R = r_{21}^{-1}$ of a closed
disk $\{p \in \mathbb{R}^2 : p_1^2 + p_2^2 \le R^2\}$ coverable by 21 closed unit disks. -/
theorem global21_max_disc :
    ∃ R : ℝ,
      (3804522530536746642619791670871356364690208294356161797466086 : ℝ) / 10^60 < R ∧
      R < (3804522530536746642619791670871356364690208294356161797466087 : ℝ) / 10^60 ∧
      IsGreatest {R' : ℝ | 0 ≤ R' ∧ ∃ c : Fin 21 → ℝ × ℝ,
        ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ R'^2 →
          ∃ i : Fin 21, (p.1 - (c i).1)^2 + (p.2 - (c i).2)^2 ≤ 1} R := by
  have hc_pos : 0 < candidate := lt_trans (by positivity) interval.1
  have h := root.1 92
  have k : numerator 92 =
      690875320868456204829888164872726710281871207634349131199870340501501092975597187547547 := rfl
  rw [mid, k, abs_le] at h
  norm_num at h
  have eq_sq : candidate^2 = solution 92 := Real.sq_sqrt (by linarith)
  have hinv_pos : 0 < candidate⁻¹ := inv_pos.mpr hc_pos
  have hmul : candidate * candidate⁻¹ = 1 := mul_inv_cancel₀ hc_pos.ne'
  have hmul_sq : solution 92 * (candidate⁻¹)^2 = 1 := by
    calc solution 92 * (candidate⁻¹)^2 = (candidate * candidate⁻¹)^2 := by
          rw [← eq_sq]; ring
      _ = 1 := by rw [hmul]; ring
  refine ⟨candidate⁻¹, ?_, ?_,
    DiskCovering.isGreatest_coverableRadiiUnitDisks_of_isLeast hc_pos optimum⟩
  · nlinarith only [h.2, hinv_pos, hmul_sq]
  · nlinarith only [h.1, hinv_pos, hmul_sq]

end Cover21

namespace DiskCovering.N21

/-- Canonical namespace alias for `Cover21.global21` (elementary squared-distance formulation). -/
theorem global :
    ∃ R : ℝ,
      (262845072403584580653861950178999493509063772851358688245421 : ℝ) / 10^60 < R ∧
      R < (262845072403584580653861950178999493509063772851358688245422 : ℝ) / 10^60 ∧
      IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 21 → ℝ × ℝ,
        ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
          ∃ i, (p.1-(c i).1)^2 + (p.2-(c i).2)^2 ≤ r^2} R :=
  Cover21.global21

/-- Canonical namespace alias for `Cover21.global21_metric` (`Metric.closedBall` formulation). -/
theorem global_metric :
    ∃ R : ℝ,
      (262845072403584580653861950178999493509063772851358688245421 : ℝ) / 10^60 < R ∧
      R < (262845072403584580653861950178999493509063772851358688245422 : ℝ) / 10^60 ∧
      IsLeast (DiskCovering.FeasibleRadii 21) R :=
  Cover21.global21_metric

/-- Canonical namespace alias for `Cover21.covering_construction21`. -/
theorem covering_construction :
    (262845072403584580653861950178999493509063772851358688245421 : ℝ) / 10^60 < Cover21.candidate ∧
    Cover21.candidate < (262845072403584580653861950178999493509063772851358688245422 : ℝ) / 10^60 ∧
    ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
      ∃ i : Fin 21,
        (p.1 - (Cover21.centers Cover21.solution i).1)^2 +
          (p.2 - (Cover21.centers Cover21.solution i).2)^2 ≤ Cover21.candidate^2 :=
  Cover21.covering_construction21

/-- Canonical namespace alias for `Cover21.lower_bound21`. -/
theorem lower_bound :
    ∀ (r : ℝ) (c : Fin 21 → ℝ × ℝ),
      0 ≤ r →
      (∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
        ∃ i : Fin 21, (p.1 - (c i).1)^2 + (p.2 - (c i).2)^2 ≤ r^2) →
      Cover21.candidate ≤ r ∧
      (262845072403584580653861950178999493509063772851358688245421 : ℝ) / 10^60 < r :=
  Cover21.lower_bound21

/-- Canonical namespace alias for `Cover21.global21_arena`. -/
theorem global_arena :
    ∃ R : ℝ,
      (262845072403584580653861950178999493509063772851358688245421 : ℝ) / 10^60 < R ∧
      R < (262845072403584580653861950178999493509063772851358688245422 : ℝ) / 10^60 ∧
      IsLeast (DiskCovering.FeasibleRadiiArena 21) R :=
  Cover21.global21_arena

/-- Canonical namespace alias for `Cover21.global21_max_disc`. -/
theorem global_max_disc :
    ∃ R : ℝ,
      (3804522530536746642619791670871356364690208294356161797466086 : ℝ) / 10^60 < R ∧
      R < (3804522530536746642619791670871356364690208294356161797466087 : ℝ) / 10^60 ∧
      IsGreatest (DiskCovering.CoverableRadiiUnitDisks 21) R :=
  Cover21.global21_max_disc

end DiskCovering.N21
