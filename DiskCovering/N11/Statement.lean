import DiskCovering.Spec
import DiskCovering.N11.Optimal
open DiskCover.Plantri.FixedRim.Eleven
set_option maxRecDepth 16000

theorem global11 :
    ∃ R : ℝ,
      (379983853119838689722261606136093214308718956152215317016388 : ℝ) / 10^60 < R ∧
      R < (379983853119838689722261606136093214308718956152215317016389 : ℝ) / 10^60 ∧
      IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 11 → ℝ × ℝ,
        ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
          ∃ i : Fin 11, (p.1 - (c i).1)^2 + (p.2 - (c i).2)^2 ≤ r^2} R := by
  refine ⟨radius11, ?_, ?_, optimum⟩
  all_goals have h := radius_interval; norm_num [digits] at h ⊢; linarith only [h]

/-- Canonical `Metric.closedBall` formulation on `EuclideanSpace ℝ (Fin 2)` for $n = 11$. -/
theorem global11_metric :
    ∃ R : ℝ,
      (379983853119838689722261606136093214308718956152215317016388 : ℝ) / 10^60 < R ∧
      R < (379983853119838689722261606136093214308718956152215317016389 : ℝ) / 10^60 ∧
      IsLeast (DiskCovering.FeasibleRadii 11) R := by
  obtain ⟨R, hlo, hhi, hleast⟩ := global11
  exact ⟨R, hlo, hhi, DiskCovering.feasibleRadiiSq_eq_metric 11 ▸ hleast⟩

/-- Explicit P87 $n = 11$ covering construction (upper bound):
the 11 centers `(candidate solution).center` isolated in `N11/Exact/Root.lean` cover the
closed unit disk at radius `radius11` (verified in `N11/Upper/Cover.lean`). -/
theorem covering_construction11 :
    (379983853119838689722261606136093214308718956152215317016388 : ℝ) / 10^60 < radius11 ∧
    radius11 < (379983853119838689722261606136093214308718956152215317016389 : ℝ) / 10^60 ∧
    ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
      ∃ i : Fin 11,
        (p.1 - ((DiskCover.Plantri.Grid.candidate solution).center i).1)^2 +
          (p.2 - ((DiskCover.Plantri.Grid.candidate solution).center i).2)^2 ≤ radius11^2 := by
  refine ⟨?_, ?_, sound realized⟩
  all_goals have h := radius_interval; norm_num [digits] at h ⊢; linarith only [h]

/-- Explicit P87 $n = 11$ universal lower bound:
for any non-negative radius $r$ and any 11 centers $c : \text{Fin } 11 \to \mathbb{R}^2$ whose
closed disks of radius $r$ cover the closed unit disk, $r \ge \text{radius11}$. -/
theorem lower_bound11 :
    ∀ (r : ℝ) (c : Fin 11 → ℝ × ℝ),
      0 ≤ r →
      (∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
        ∃ i : Fin 11, (p.1 - (c i).1)^2 + (p.2 - (c i).2)^2 ≤ r^2) →
      radius11 ≤ r ∧
      (379983853119838689722261606136093214308718956152215317016388 : ℝ) / 10^60 < r := by
  intro r c hr hc
  have hle : radius11 ≤ r := optimum.2 ⟨hr, c, hc⟩
  refine ⟨hle, ?_⟩
  have h := radius_interval
  norm_num [digits] at h ⊢
  linarith only [h.1, hle]

/-- MinMax Arena P87 `[0, 2]^2` container convention for $n = 11$: minimum covering radius for
the closed unit disk centered at $(1, 1)$, $\{p \in \mathbb{R}^2 : (p_1 - 1)^2 + (p_2 - 1)^2 \le 1\}$. -/
theorem global11_arena :
    ∃ R : ℝ,
      (379983853119838689722261606136093214308718956152215317016388 : ℝ) / 10^60 < R ∧
      R < (379983853119838689722261606136093214308718956152215317016389 : ℝ) / 10^60 ∧
      IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 11 → ℝ × ℝ,
        ∀ p : ℝ × ℝ, (p.1 - 1)^2 + (p.2 - 1)^2 ≤ 1 →
          ∃ i : Fin 11, (p.1 - (c i).1)^2 + (p.2 - (c i).2)^2 ≤ r^2} R := by
  obtain ⟨R, hlo, hhi, hleast⟩ := global11
  refine ⟨R, hlo, hhi, ?_⟩
  change IsLeast (DiskCovering.FeasibleRadiiArena 11) R
  rw [DiskCovering.feasibleRadiiArena_eq_sq]
  exact hleast

/-- MinMax Arena P87 reciprocal score convention for $n = 11$: maximum radius $R = r_{11}^{-1}$
of a closed disk $\{p \in \mathbb{R}^2 : p_1^2 + p_2^2 \le R^2\}$ coverable by 11 closed unit disks. -/
theorem global11_max_disc :
    ∃ R : ℝ,
      (2631690772619808205521501159505696105167116847823853445969749 : ℝ) / 10^60 < R ∧
      R < (2631690772619808205521501159505696105167116847823853445969750 : ℝ) / 10^60 ∧
      IsGreatest {R' : ℝ | 0 ≤ R' ∧ ∃ c : Fin 11 → ℝ × ℝ,
        ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ R'^2 →
          ∃ i : Fin 11, (p.1 - (c i).1)^2 + (p.2 - (c i).2)^2 ≤ 1} R := by
  have hi := radius_interval
  norm_num [digits] at hi
  have hr_pos : 0 < radius11 := lt_trans (by positivity) hi.1
  have h := abs_le.mp (root.1 56)
  unfold Cover11.mid at h
  rw [show Cover11.numerator 56 =
      1443877286317991431326342415014707733907928813731085463236241780571050056130439355734111
      by rfl] at h
  norm_num at h
  have hinv_pos : 0 < radius11⁻¹ := inv_pos.mpr hr_pos
  have hmul : radius11 * radius11⁻¹ = 1 := mul_inv_cancel₀ hr_pos.ne'
  have hmul_sq : solution 56 * (radius11⁻¹)^2 = 1 := by
    calc solution 56 * (radius11⁻¹)^2 = (radius11 * radius11⁻¹)^2 := by
          rw [← square]; ring
      _ = 1 := by rw [hmul]; ring
  refine ⟨radius11⁻¹, ?_, ?_,
    DiskCovering.isGreatest_coverableRadiiUnitDisks_of_isLeast hr_pos optimum⟩
  · nlinarith only [h.2, hinv_pos, hmul_sq]
  · nlinarith only [h.1, hinv_pos, hmul_sq]

namespace DiskCovering.N11

/-- Canonical namespace alias for `global11` (elementary squared-distance formulation). -/
theorem global :
    ∃ R : ℝ,
      (379983853119838689722261606136093214308718956152215317016388 : ℝ) / 10^60 < R ∧
      R < (379983853119838689722261606136093214308718956152215317016389 : ℝ) / 10^60 ∧
      IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 11 → ℝ × ℝ,
        ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
          ∃ i : Fin 11, (p.1 - (c i).1)^2 + (p.2 - (c i).2)^2 ≤ r^2} R :=
  global11

/-- Canonical namespace alias for `global11_metric` (`Metric.closedBall` formulation). -/
theorem global_metric :
    ∃ R : ℝ,
      (379983853119838689722261606136093214308718956152215317016388 : ℝ) / 10^60 < R ∧
      R < (379983853119838689722261606136093214308718956152215317016389 : ℝ) / 10^60 ∧
      IsLeast (DiskCovering.FeasibleRadii 11) R :=
  global11_metric

/-- Canonical namespace alias for `covering_construction11`. -/
theorem covering_construction :
    (379983853119838689722261606136093214308718956152215317016388 : ℝ) / 10^60 < radius11 ∧
    radius11 < (379983853119838689722261606136093214308718956152215317016389 : ℝ) / 10^60 ∧
    ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
      ∃ i : Fin 11,
        (p.1 - ((DiskCover.Plantri.Grid.candidate solution).center i).1)^2 +
          (p.2 - ((DiskCover.Plantri.Grid.candidate solution).center i).2)^2 ≤ radius11^2 :=
  covering_construction11

/-- Canonical namespace alias for `lower_bound11`. -/
theorem lower_bound :
    ∀ (r : ℝ) (c : Fin 11 → ℝ × ℝ),
      0 ≤ r →
      (∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
        ∃ i : Fin 11, (p.1 - (c i).1)^2 + (p.2 - (c i).2)^2 ≤ r^2) →
      radius11 ≤ r ∧
      (379983853119838689722261606136093214308718956152215317016388 : ℝ) / 10^60 < r :=
  lower_bound11

/-- Canonical namespace alias for `global11_arena`. -/
theorem global_arena :
    ∃ R : ℝ,
      (379983853119838689722261606136093214308718956152215317016388 : ℝ) / 10^60 < R ∧
      R < (379983853119838689722261606136093214308718956152215317016389 : ℝ) / 10^60 ∧
      IsLeast (DiskCovering.FeasibleRadiiArena 11) R :=
  global11_arena

/-- Canonical namespace alias for `global11_max_disc`. -/
theorem global_max_disc :
    ∃ R : ℝ,
      (2631690772619808205521501159505696105167116847823853445969749 : ℝ) / 10^60 < R ∧
      R < (2631690772619808205521501159505696105167116847823853445969750 : ℝ) / 10^60 ∧
      IsGreatest (DiskCovering.CoverableRadiiUnitDisks 11) R :=
  global11_max_disc

end DiskCovering.N11
