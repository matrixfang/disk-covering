import DiskCovering.N22.Classification.Target22

namespace DiskCover.TwentyTwo
set_option maxHeartbeats 1200000
theorem wedge {x y p q : ℝ} (hp : 1 ≤ p) (_hp' : p ≤ 2)
    (hq : 0 ≤ q) (e : p^2+q^2 = 2*p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (slope : p*y ≤ q*x)
    (disk : x^2+y^2 ≤ (3*p-1)^2+q^2) :
    x^2+y^2 ≤ 1 ∨ (x-p)^2+(y-q)^2 ≤ 1 ∨
    (x-2*p)^2+y^2 ≤ 1 ∨ (x-2*p)^2+(y-2*q)^2 ≤ 1 := by
  by_cases a : x^2+y^2 ≤ 1
  · exact .inl a
  right
  have low : 1 < x^2+y^2 := lt_of_not_ge a
  have pos : 0 < p := by linarith
  have bound (k : ℝ) (h : x ≤ k*p) : y ≤ k*q := by
    apply le_of_mul_le_mul_left _ pos
    linarith [mul_le_mul_of_nonneg_left h hq]
  by_cases b : x ≤ 1
  · left
    have byq : y ≤ q := by simpa using bound 1 (by linarith)
    have xp : p ≤ 1+x := by
      have g : y^2 ≤ q^2 := by nlinarith
      by_contra! f
      nlinarith [mul_nonneg (show 0 ≤ p-1-x by linarith) (show 0 ≤ p-1+x by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ 1+x-p by linarith)]
  by_cases c : x ≤ 2*p-1
  · left
    have v := bound 2 (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ x-1 by linarith) (show 0 ≤ 2*p-1-x by linarith)]
  by_cases mid : x ≤ p+1
  · have aux (z : ℝ) (hz : 0 ≤ z) (le : z ≤ q) :
        (x-p)^2+(z-q)^2 ≤ 1 ∨ (x-2*p)^2+z^2 ≤ 1 := by
      by_cases m : (x-2*p)^2+z^2 ≤ 1
      · exact .inr m
      left
      nlinarith [mul_nonneg (show 0 ≤ x-2*p+1 by linarith) (show 0 ≤ p+1-x by linarith)]
    rcases le_total y q with t|t
    · exact (aux y hy t).imp_right Or.inl
    have v := bound 2 (by linarith)
    rcases aux (2*q-y) (by linarith) (by linarith) with h|h
    · left; linarith
    right; right; linarith
  right
  by_cases d : 3*p-1 ≤ x
  · left
    nlinarith [mul_le_mul_of_nonneg_left d pos.le]
  have g : (x-2*p)^2+q^2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ x-(p+1) by linarith) (show 0 ≤ 3*p-1-x by linarith)]
  rcases le_total y q with t|t
  · left; nlinarith
  right
  have u := bound 3 (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr u)]
end DiskCover.TwentyTwo
