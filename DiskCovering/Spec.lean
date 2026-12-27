import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Canonical Metric Space Specification for Unit-Disk Covering

This module provides the standard `EuclideanSpace ℝ (Fin 2)` and `Metric.closedBall`
formulation of the $n$-disk covering problem for the closed unit disk, together with an
equivalence proof connecting it to the elementary `ℝ × ℝ` squared-distance predicate
used throughout the internal geometric and certificate modules.
-/

namespace DiskCovering

/-- The Euclidean plane $\mathbb{R}^2$ equipped with its standard $L^2$ metric. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Canonical set of feasible covering radii using Mathlib's `Metric.closedBall` on `Plane`:
$r \ge 0$ and there exist $n$ centers $c_i \in \mathbb{R}^2$ whose closed balls of radius $r$
cover the closed unit disk $\overline{B}(0, 1)$. -/
def FeasibleRadii (n : ℕ) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ ∃ c : Fin n → Plane,
    Metric.closedBall (0 : Plane) 1 ⊆ ⋃ i : Fin n, Metric.closedBall (c i) r}

/-- Elementary squared-distance formulation on `ℝ × ℝ` used in `global11` and `Cover21.global21`. -/
def FeasibleRadiiSq (n : ℕ) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ ∃ c : Fin n → ℝ × ℝ,
    ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
      ∃ i : Fin n, (p.1 - (c i).1)^2 + (p.2 - (c i).2)^2 ≤ r^2}

/-- MinMax Arena P87 container convention: feasible covering radii for the closed unit disk
centered at $(1, 1)$ inside $[0, 2]^2$, i.e. $\{p \in \mathbb{R}^2 : (p_1 - 1)^2 + (p_2 - 1)^2 \le 1\}$. -/
def FeasibleRadiiArena (n : ℕ) : Set ℝ :=
  {r : ℝ | 0 ≤ r ∧ ∃ c : Fin n → ℝ × ℝ,
    ∀ p : ℝ × ℝ, (p.1 - 1)^2 + (p.2 - 1)^2 ≤ 1 →
      ∃ i : Fin n, (p.1 - (c i).1)^2 + (p.2 - (c i).2)^2 ≤ r^2}

/-- MinMax Arena P87 reciprocal score convention: radii $R \ge 0$ of a closed target disk
$\{p \in \mathbb{R}^2 : p_1^2 + p_2^2 \le R^2\}$ coverable by $n$ closed unit disks (radius $1$). -/
def CoverableRadiiUnitDisks (n : ℕ) : Set ℝ :=
  {R : ℝ | 0 ≤ R ∧ ∃ c : Fin n → ℝ × ℝ,
    ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ R^2 →
      ∃ i : Fin n, (p.1 - (c i).1)^2 + (p.2 - (c i).2)^2 ≤ 1}

/-- Translation invariance between the $(1, 1)$-centered Arena container formulation and
the $(0, 0)$-centered unit-disk formulation for every $n$. -/
theorem feasibleRadiiArena_eq_sq (n : ℕ) :
    FeasibleRadiiArena n = FeasibleRadiiSq n := by
  ext r
  simp only [FeasibleRadiiArena, FeasibleRadiiSq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hr, c, hc⟩
    refine ⟨hr, fun i => ((c i).1 - 1, (c i).2 - 1), fun p hp => ?_⟩
    obtain ⟨i, hi⟩ := hc (p.1 + 1, p.2 + 1) (by simpa only [add_sub_cancel_right] using hp)
    exact ⟨i, by linarith⟩
  · rintro ⟨hr, c, hc⟩
    refine ⟨hr, fun i => ((c i).1 + 1, (c i).2 + 1), fun p hp => ?_⟩
    obtain ⟨i, hi⟩ := hc (p.1 - 1, p.2 - 1) hp
    exact ⟨i, by linarith⟩

/-- Reciprocal scaling duality: if $r > 0$ is the minimum covering radius of the closed unit disk
by $n$ equal disks (`IsLeast (FeasibleRadiiSq n) r`), then $R = r^{-1}$ is the maximum radius of
a closed disk coverable by $n$ closed unit disks (`IsGreatest (CoverableRadiiUnitDisks n) r⁻¹`). -/
theorem isGreatest_coverableRadiiUnitDisks_of_isLeast {n : ℕ} {r : ℝ}
    (hr : 0 < r) (hleast : IsLeast (FeasibleRadiiSq n) r) :
    IsGreatest (CoverableRadiiUnitDisks n) r⁻¹ := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hr_sq_pos : 0 < r^2 := sq_pos_of_pos hr
  constructor
  · obtain ⟨_, c, hc⟩ := hleast.1
    refine ⟨inv_nonneg.mpr hr.le, fun i => ((c i).1 / r, (c i).2 / r), fun p hp => ?_⟩
    have hq : (p.1 * r)^2 + (p.2 * r)^2 ≤ 1 := by
      have h1 : (p.1^2 + p.2^2) * r^2 ≤ (r⁻¹)^2 * r^2 :=
        mul_le_mul_of_nonneg_right hp hr_sq_pos.le
      have h2 : (r⁻¹)^2 * r^2 = 1 := by field_simp
      nlinarith
    obtain ⟨i, hi⟩ := hc (p.1 * r, p.2 * r) hq
    refine ⟨i, ?_⟩
    have hscale : ((p.1 - (c i).1 / r)^2 + (p.2 - (c i).2 / r)^2) * r^2 =
        (p.1 * r - (c i).1)^2 + (p.2 * r - (c i).2)^2 := by
      field_simp
    nlinarith
  · rintro R ⟨hR0, c, hc⟩
    rcases eq_or_lt_of_le hR0 with rfl | hRpos
    · exact inv_nonneg.mpr hr.le
    · have hR_ne : R ≠ 0 := hRpos.ne'
      have hR_sq_pos : 0 < R^2 := sq_pos_of_pos hRpos
      have hmem : R⁻¹ ∈ FeasibleRadiiSq n := by
        refine ⟨inv_nonneg.mpr hRpos.le, fun i => ((c i).1 / R, (c i).2 / R), fun p hp => ?_⟩
        have hq : (p.1 * R)^2 + (p.2 * R)^2 ≤ R^2 := by nlinarith
        obtain ⟨i, hi⟩ := hc (p.1 * R, p.2 * R) hq
        refine ⟨i, ?_⟩
        have hscale : ((p.1 - (c i).1 / R)^2 + (p.2 - (c i).2 / R)^2) * R^2 =
            (p.1 * R - (c i).1)^2 + (p.2 * R - (c i).2)^2 := by
          field_simp
        have hinv : (R⁻¹)^2 * R^2 = 1 := by field_simp
        nlinarith
      have hr_le : r ≤ R⁻¹ := hleast.2 hmem
      have hmul : r * R ≤ 1 := by
        have h1 : r * R ≤ R⁻¹ * R := mul_le_mul_of_nonneg_right hr_le hRpos.le
        have h2 : R⁻¹ * R = 1 := inv_mul_cancel₀ hR_ne
        linarith
      have hrinv_pos : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
      have h3 : r⁻¹ * (r * R) ≤ r⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul hrinv_pos
      have h4 : r⁻¹ * (r * R) = R := by field_simp
      linarith

private noncomputable def toPlane (p : ℝ × ℝ) : Plane := !₂[p.1, p.2]
private def ofPlane (x : Plane) : ℝ × ℝ := (x 0, x 1)

private theorem dist_toPlane (p q : ℝ × ℝ) :
    dist (toPlane p) (toPlane q) = Real.sqrt ((p.1 - q.1)^2 + (p.2 - q.2)^2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [toPlane, Real.dist_eq, sq_abs]

private theorem sq_le_iff_sqrt_le {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    a ≤ r^2 ↔ Real.sqrt a ≤ r := by
  constructor
  · intro h
    calc Real.sqrt a ≤ Real.sqrt (r^2) := Real.sqrt_le_sqrt h
      _ = r := Real.sqrt_sq hr
  · intro h
    calc a = (Real.sqrt a)^2 := (Real.sq_sqrt ha).symm
      _ ≤ r^2 := pow_le_pow_left₀ (Real.sqrt_nonneg a) h 2

/-- Equivalence between the elementary `ℝ × ℝ` squared-distance formulation and
Mathlib's `EuclideanSpace ℝ (Fin 2)` + `Metric.closedBall` formulation for every $n$. -/
theorem feasibleRadiiSq_eq_metric (n : ℕ) :
    FeasibleRadiiSq n = FeasibleRadii n := by
  ext r
  simp only [FeasibleRadiiSq, FeasibleRadii, Set.mem_ofPred_eq,
    Set.subset_def, Set.mem_iUnion, Metric.mem_closedBall]
  constructor
  · rintro ⟨hr, c, hc⟩
    refine ⟨hr, fun i => toPlane (c i), fun x hx => ?_⟩
    have heq : toPlane (ofPlane x) = x := by ext j; fin_cases j <;> rfl
    have h0 : toPlane (0, 0) = (0 : Plane) := by ext j; fin_cases j <;> rfl
    have hdist0 := dist_toPlane (ofPlane x) (0, 0)
    rw [heq, h0] at hdist0
    have hx_sqrt : Real.sqrt (((ofPlane x).1 - 0)^2 + ((ofPlane x).2 - 0)^2) ≤ 1 := by
      rw [← hdist0]; exact hx
    have hx_sq : (ofPlane x).1^2 + (ofPlane x).2^2 ≤ 1 := by
      have h1 := (sq_le_iff_sqrt_le (by positivity) (by norm_num : (0 : ℝ) ≤ 1)).mpr hx_sqrt
      linarith
    obtain ⟨i, hi⟩ := hc (ofPlane x) hx_sq
    refine ⟨i, ?_⟩
    have hdist_i := dist_toPlane (ofPlane x) (c i)
    rw [heq] at hdist_i
    rw [hdist_i]
    exact (sq_le_iff_sqrt_le (by positivity) hr).mp hi
  · rintro ⟨hr, c, hc⟩
    refine ⟨hr, fun i => ofPlane (c i), fun p hp => ?_⟩
    have h0 : toPlane (0, 0) = (0 : Plane) := by ext j; fin_cases j <;> rfl
    have hdist0 := dist_toPlane p (0, 0)
    rw [h0] at hdist0
    have hp_sqrt : Real.sqrt ((p.1 - 0)^2 + (p.2 - 0)^2) ≤ 1 := by
      simpa [sub_zero] using
        (sq_le_iff_sqrt_le (a := p.1^2 + p.2^2) (r := 1) (by positivity) (by norm_num)).mp
          (by linarith)
    have hp_dist : dist (toPlane p) (0 : Plane) ≤ 1 := by
      rw [hdist0]; exact hp_sqrt
    obtain ⟨i, hi⟩ := hc (toPlane p) hp_dist
    refine ⟨i, ?_⟩
    have heq : toPlane (ofPlane (c i)) = c i := by ext j; fin_cases j <;> rfl
    have hdist_i := dist_toPlane p (ofPlane (c i))
    rw [heq] at hdist_i
    rw [hdist_i] at hi
    exact (sq_le_iff_sqrt_le (by positivity) hr).mpr hi

end DiskCovering
