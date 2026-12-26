import DiskCovering.N21.Classification.Layer21
import Mathlib.Tactic.LinearCombination
namespace DiskCover.Plantri.Grid
open Real
set_option maxHeartbeats 1600000
-- Local copies of the generic angle lemmas from E11Arc and ForceBounds.
theorem sector {a x b : ℝ} (u v k : ℝ) (lo : a ≤ x) (hi : x ≤ b) (width : b-a < π)
    (pos : 0 ≤ k) (left : k ≤ u*cos a+v*sin a) (right : k ≤ u*cos b+v*sin b) :
    k ≤ u*(pt x).1 + v*(pt x).2 := by
  rcases lo.eq_or_lt with rfl|l
  · exact left
  have p := sin_pos_of_pos_of_lt_pi (show 0 < b-a by linarith) width
  have t := mul_le_mul_of_nonneg_right left
    (sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ b-x) (by linarith))
  have r := mul_le_mul_of_nonneg_right right
    (sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ x-a) (by linarith))
  have h : sin (b-a) ≤ sin (b-x)+sin (x-a) := by
    rw [show b-a=(b-x)+(x-a) by ring,sin_add]
    have y := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ b-x) (by linarith)
    have z := sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ x-a) (by linarith)
    nlinarith [cos_le_one (x-a),cos_le_one (b-x)]
  have u' := mul_le_mul_of_nonneg_left h pos
  apply le_of_mul_le_mul_right _ p
  simp only [sin_sub,pt] at t r u' ⊢
  linarith only [t,r,u']
theorem close_angle {p : P} {a : ℝ} (one : sq p = 1)
    (close : d p (pt a) ≤ 1/1000000) :
    ∃ t, pt t = p ∧ |t-a| ≤ 100000*unit := by
  let u := cos a*p.1+sin a*p.2
  let v := cos a*p.2-sin a*p.1
  have sum : u^2+v^2=1 := by
    unfold u v
    unfold sq at one
    linear_combination (p.1^2+p.2^2)*cos_sq_add_sin_sq a + one
  have hu : 9999/10000 ≤ u := by
    unfold d pt at close; dsimp at close
    unfold sq at one
    unfold u
    linarith [cos_sq_add_sin_sq a]
  have eq := cos_arccos (show -1 ≤ u by linarith) (show u ≤ 1 by nlinarith [sq_nonneg v])
  have small : arccos u ≤ 100000*unit := by
    by_contra! h
    have m := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ 100000*unit by unfold unit; positivity)
      (arccos_le_pi u) h
    have b := TwentyOne.upperCos 100000 (by decide) 99900 (by decide +kernel)
    norm_num at b
    linarith
  have sv : sin (arccos u)^2 = v^2 := by linarith [sin_sq_add_cos_sq (arccos u),congrArg (· ^ 2) eq]
  have ang : ∃ b, cos b=u ∧ sin b=v ∧ |b| ≤ 100000*unit := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sv with h|h
    · exact ⟨_,eq,h,by rwa [abs_of_nonneg (arccos_nonneg _)]⟩
    exact ⟨-arccos u,by rwa [cos_neg],by rw [sin_neg,h,neg_neg],by rwa [abs_neg,abs_of_nonneg (arccos_nonneg _)]⟩
  obtain ⟨b,h,k,l⟩ := ang
  refine ⟨a+b,?_,by simpa using l⟩
  ext <;> simp only [pt,cos_add,sin_add,h,k,u,v]
  · linear_combination p.1 * cos_sq_add_sin_sq a
  · linear_combination p.2 * cos_sq_add_sin_sq a

theorem arc_inside {a b s : ℝ} {c : P} (len : b-a < π) (cap : s ≤ 1)
    (ha : d (pt a) c ≤ s) (hb : d (pt b) c ≤ s) :
    ∀ t ∈ Set.Icc a b, d (pt t) c ≤ s := by
  intro t ht
  have draw (x : ℝ) : d (pt x) c = 1+sq c-2*(c.1*cos x+c.2*sin x) := by
    simp only [pt,d,sq]
    linarith [cos_sq_add_sin_sq x]
  rw [draw] at ha hb ⊢
  have h := sector c.1 c.2 ((1+sq c-s)/2) ht.1 ht.2 len
    (by have : 0 ≤ sq c := by unfold sq; positivity
        linarith) (by linarith) (by linarith)
  simp only [pt] at h
  linarith
theorem near_cos (n a : ℤ) (hn : |n| ≤ 15000000)
    (check : |C n * 10000000 - a * S| + E * 10000000 ≤ S*2) :
    |cos (n*unit) - a/10000000| ≤ 2/10000000 := by
  have v : |(C n:ℝ)*10000000 - a * (S:ℝ)| + E * (10000000:ℝ) ≤ (S:ℝ)*2 := by exact_mod_cast check
  rw [abs_le]
  have y := abs_le.mp (approx n hn)
  have g := abs_le.mp (show |(C n:ℝ)*10000000 - a * (S:ℝ)| ≤ (S:ℝ)*2 - E*10000000 by linarith)
  constructor <;> apply le_of_mul_le_mul_left _ (show (0:ℝ) < S by norm_num [S]) <;> linarith

theorem near_sin (n a : ℤ) (hn : |2500000-n| ≤ 15000000)
    (check : |C (2500000-n) * 10000000 - a * S| + E * 10000000 ≤ S*2) :
    |sin (n*unit) - a/10000000| ≤ 2/10000000 := by
  have f := near_cos _ _ hn check
  rw [show ((2500000-n:ℤ):ℝ)*unit = π/2-n*unit by push_cast; unfold unit; ring,cos_pi_div_two_sub] at f
  exact f

theorem near_sq {x y a b : ℝ} (u : |x-a| ≤ 2/10000000) (v : |y-b| ≤ 2/10000000) :
    (x-y)^2 ≤ (|a-b|+4/10000000)^2 := by
  have q : |x-y| ≤ |a-b|+4/10000000 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp u,abs_le.mp v,le_abs_self (a-b),neg_le_abs (a-b)]
  simpa using pow_le_pow_left₀ (abs_nonneg _) q 2

end DiskCover.Plantri.Grid
#print axioms DiskCover.Plantri.Grid.arc_inside
