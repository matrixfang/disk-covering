import Micro24
import DiskCovering.Spec

namespace DiskCovering.N24
open Cover24
set_option maxRecDepth 16000

theorem optimal24 : IsLeast (FeasibleRadiiSq 24) candidate :=
  (Micro.sharp24.2 solution root.1 root.2).2

theorem global :
    ∃ r : ℝ,
    (245301650168523909950581281845913154110540814246744181950122 : ℝ) / 10^60 < r ∧
    r < (245301650168523909950581281845913154110540814246744181950123 : ℝ) / 10^60 ∧
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 24 → ℝ × ℝ,
        ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
          ∃ i : Fin 24, (p.1-(c i).1)^2 + (p.2-(c i).2)^2 ≤ r^2} r :=
  ⟨candidate, interval.1, interval.2, optimal24⟩

theorem global_metric :
    ∃ r : ℝ,
    (245301650168523909950581281845913154110540814246744181950122 : ℝ) / 10^60 < r ∧
    r < (245301650168523909950581281845913154110540814246744181950123 : ℝ) / 10^60 ∧
    IsLeast (DiskCovering.FeasibleRadii 24) r := by
  rw [← DiskCovering.feasibleRadiiSq_eq_metric]
  exact global

theorem global_arena :
    ∃ r : ℝ,
    (245301650168523909950581281845913154110540814246744181950122 : ℝ) / 10^60 < r ∧
    r < (245301650168523909950581281845913154110540814246744181950123 : ℝ) / 10^60 ∧
    IsLeast (DiskCovering.FeasibleRadiiArena 24) r := by
  rw [DiskCovering.feasibleRadiiArena_eq_sq]
  exact global

theorem exact : IsLeast (FeasibleRadii 24) candidate := by
  rw [← feasibleRadiiSq_eq_metric]
  exact optimal24

theorem max_disc : IsGreatest (CoverableRadiiUnitDisks 24) candidate⁻¹ :=
  isGreatest_coverableRadiiUnitDisks_of_isLeast (n := 24)
    (lt_trans (by positivity) interval.1) optimal24

end DiskCovering.N24
