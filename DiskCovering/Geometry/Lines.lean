import DiskCovering.Geometry.Extrema
import Mathlib.Analysis.Real.Sqrt

namespace DiskCover
variable {n : ℕ}

-- Compare u ≤ v √w by polynomial signs, including either zero case.
def radicalLE (u v w : ℝ) : Prop :=
  (0 ≤ v ∧ (u ≤ 0 ∨ u^2 ≤ v^2*w)) ∨
  (v < 0 ∧ u ≤ 0 ∧ v^2*w ≤ u^2)

theorem radical_iff (u v w : ℝ) (hw : 0 ≤ w) :
    radicalLE u v w ↔ u ≤ v * Real.sqrt w := by
  have e : (v * Real.sqrt w)^2 = v^2*w := by rw [mul_pow, Real.sq_sqrt hw]
  unfold radicalLE
  rcases le_or_gt 0 v with h | h
  · have z := mul_nonneg h (Real.sqrt_nonneg w)
    simp only [h, not_lt.mpr h, true_and, false_and, or_false, ← e]
    constructor
    · rintro (a|a)
      · exact a.trans z
      · nlinarith
    · intro a
      rcases le_total u 0 with hu|hu
      · exact .inl hu
      · exact .inr (pow_le_pow_left₀ hu a 2)
  · have z := mul_nonpos_of_nonpos_of_nonneg h.le (Real.sqrt_nonneg w)
    simp only [h, not_le.mpr h, true_and, false_and, false_or, ← e]
    constructor
    · rintro ⟨hu,ha⟩
      nlinarith
    · intro a
      exact ⟨a.trans z, by nlinarith⟩

def perp (a : P) : P := (-a.2,a.1)

-- The two ends of the chord dot a p = b, with common denominator sq a.
def chord (c : Layout n) (s : ℝ) (a : P) (b : ℝ) : Prop :=
  0 < sq a → b^2 ≤ sq a → ∀ sign : Bool, ∃ i,
    radicalLE (sq a * (1 + sq (c i) - s) - 2*b*dot a (c i))
      (2*(if sign then (1:ℝ) else -1)*cross a (c i)) (sq a - b^2)

private theorem chord_point (c : Layout n) (s : ℝ) (a : P) (b : ℝ)
    (ha : 0 < sq a) (hb : b^2 ≤ sq a)
    (p : P) (hp : sq p = 1) (he : dot a p = b)
    (sign : Bool) (hz : cross a p = (if sign then (1:ℝ) else -1)*Real.sqrt (sq a-b^2))
    (i : Fin n) :
    radicalLE (sq a * (1 + sq (c i) - s) - 2*b*dot a (c i))
      (2*(if sign then (1:ℝ) else -1)*cross a (c i)) (sq a - b^2) ↔ d p (c i) ≤ s := by
  rw [radical_iff _ _ _ (sub_nonneg.mpr hb)]
  have id : sq a * (d p (c i) - s) =
      sq a * (1 + sq (c i) - s) - 2*b*dot a (c i) - 2*cross a p*cross a (c i) := by
    rw [← he, ← hp]
    unfold d dot cross sq
    ring
  rw [hz] at id
  conv_rhs => rw [← sub_nonpos, ← mul_le_mul_iff_right₀ ha, mul_zero, id]
  constructor <;> intro h <;> linarith only [h]

theorem chord_iff (c : Layout n) (s : ℝ) (a : P) (b : ℝ) :
    chord c s a b ↔ (0 < sq a → ∀ p, sq p = 1 → dot a p = b → ∃ i, d p (c i) ≤ s) := by
  constructor
  · intro ok ha p hp he
    have eq : (cross a p)^2 = sq a - b^2 := by
      have id : (cross a p)^2 + (dot a p)^2 = sq a * sq p := by
        unfold cross dot sq
        ring
      rw [he,hp] at id
      linarith
    have hb : b^2 ≤ sq a := by linarith [sq_nonneg (cross a p)]
    have sign : ∃ t : Bool, cross a p = (if t then (1:ℝ) else -1)*Real.sqrt (sq a-b^2) := by
      rw [← eq, Real.sqrt_sq_eq_abs]
      rcases le_total 0 (cross a p) with h|h
      · exact ⟨true,by simp [abs_of_nonneg h]⟩
      · exact ⟨false,by simp [abs_of_nonpos h]⟩
    obtain ⟨t,ht⟩ := sign
    obtain ⟨i,hi⟩ := ok ha hb t
    exact ⟨i,(chord_point c s a b ha hb p hp he t ht i).mp hi⟩
  intro ok ha hb t
  let z := (if t then (1:ℝ) else -1)*Real.sqrt (sq a-b^2)
  have hz : z^2 = sq a-b^2 := by
    unfold z
    rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr hb)]
    cases t <;> simp
  let p : P := ((b*a.1-z*a.2)/sq a,(b*a.2+z*a.1)/sq a)
  have hp : sq p = 1 := by
    change ((b*a.1-z*a.2)/sq a)^2+((b*a.2+z*a.1)/sq a)^2 = 1
    field_simp
    calc
      _ = (b^2+z^2)*sq a := by unfold sq; ring
      _ = _ := by rw [hz]; ring
  have he : dot a p = b := by
    simp only [dot,p]
    field_simp
    unfold sq
    ring
  have hc : cross a p = z := by
    simp only [cross,p]
    field_simp
    unfold sq
    ring
  obtain ⟨i,hi⟩ := ok ha p hp he
  exact ⟨i,(chord_point c s a b ha hb p hp he t hc i).mpr hi⟩

end DiskCover
