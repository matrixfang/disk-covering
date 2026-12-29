import Optimal23
import DiskCovering.Spec

namespace DiskCovering.N23
open Cover23
set_option maxRecDepth 16000

theorem global :
    ∃ r : ℝ,
    (249953776586050183252369502777379010046867111695424496992599 : ℝ) / 10^60 < r ∧
    r < (249953776586050183252369502777379010046867111695424496992600 : ℝ) / 10^60 ∧
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 23 → ℝ × ℝ,
        ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
          ∃ i : Fin 23, (p.1-(c i).1)^2 + (p.2-(c i).2)^2 ≤ r^2} r :=
  ⟨candidate, interval.1, interval.2, optimal23⟩

theorem global_metric :
    ∃ r : ℝ,
    (249953776586050183252369502777379010046867111695424496992599 : ℝ) / 10^60 < r ∧
    r < (249953776586050183252369502777379010046867111695424496992600 : ℝ) / 10^60 ∧
    IsLeast (DiskCovering.FeasibleRadii 23) r := by
  rw [← DiskCovering.feasibleRadiiSq_eq_metric]
  exact global

theorem global_arena :
    ∃ r : ℝ,
    (249953776586050183252369502777379010046867111695424496992599 : ℝ) / 10^60 < r ∧
    r < (249953776586050183252369502777379010046867111695424496992600 : ℝ) / 10^60 ∧
    IsLeast (DiskCovering.FeasibleRadiiArena 23) r := by
  rw [DiskCovering.feasibleRadiiArena_eq_sq]
  exact global

theorem exact : IsLeast (FeasibleRadii 23) candidate := by
  rw [← feasibleRadiiSq_eq_metric]
  exact optimal23

theorem max_disc : IsGreatest (CoverableRadiiUnitDisks 23) candidate⁻¹ :=
  isGreatest_coverableRadiiUnitDisks_of_isLeast (n := 23)
    (lt_trans (by positivity) interval.1) optimal23

end DiskCovering.N23
