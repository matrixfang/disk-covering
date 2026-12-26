import DiskCovering.Geometry.Extrema
namespace DiskCover.FiniteStress
open Finset

theorem penalty {I : Type*} [Fintype I] {x w : I → ℝ} {k : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i)
    (cut : ∀ i, 0 < w i → x i ≤ k) :
    ∑ i, w i * x i ^ 2 ≤ k * ∑ i, w i * x i := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rcases (hw i).eq_or_lt with h|h
  · simp [← h]
  linarith only [mul_le_mul_of_nonneg_right (cut i h) (mul_nonneg (hw i) (hx i))]

/-- A finite strict improvement contradicts the stress bound. No infinitesimal
regularity, uniqueness or control of the zero-weight sites is needed. -/
theorem reject {I J : Type*} [Fintype I] [Fintype J]
    {w u : I → ℝ} {l v : J → ℝ} {Q a b c R K : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hl : ∀ j, 0 ≤ l j)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ R)
    (budget : ∀ i, 0 < w i → ∑ j, l j ≤ K*w i)
    (radius : 0 ≤ R) (pb : 0 ≤ b) (pc : 0 ≤ c)
    (gap : 1 + b*(K*R) + c*R ≤ a)
    (balance : ∑ i, w i*u i = ∑ j, l j*v j)
    (drop : Q < ∑ i, w i*u i)
    (rigid : a * (∑ j, l j*v j) ≤ Q +
      b*(∑ i, w i*u i^2) + c*(∑ j, l j*v j^2)) : False := by
  have one (i : I) (h : 0 < w i) : u i ≤ K*R := by
    apply le_of_mul_le_mul_left _ h
    calc
      _ ≤ ∑ i, w i*u i := single_le_sum (f:=fun i => w i*u i)
        (fun j _ => mul_nonneg (hw j) (hu j)) (mem_univ _)
      _ = _ := balance
      _ ≤ ∑ j, l j*R := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j).2 (hl j)
      _ = _ := (sum_mul _ _ _).symm
      _ ≤ K*w i*R := mul_le_mul_of_nonneg_right (budget i h) radius
      _ = _ := by ring
  have p := mul_le_mul_of_nonneg_left (penalty hw hu one) pb
  have q := mul_le_mul_of_nonneg_left (penalty hl (fun j => (hv j).1)
    (fun j _ => (hv j).2)) pc
  have nonneg : 0 ≤ ∑ j, l j*v j := sum_nonneg fun j _ => mul_nonneg (hl j) (hv j).1
  rw [balance] at p drop
  linarith only [p,q,drop,rigid,mul_le_mul_of_nonneg_right gap nonneg]

theorem radius21 : (1:ℝ) + 3*(12*(1/400)) + 8*(1/400) ≤ 111/100 := by norm_num

#print axioms reject
#print axioms radius21
end DiskCover.FiniteStress
