import DiskCovering.Geometry.Extrema
namespace DiskCover
open Finset
variable {ι : Type*}

theorem coord_variance (I : Finset ι) (w x : ι → ℝ) :
    ∑ i ∈ I, ∑ j ∈ I, w i*w j*(x i-x j)^2 =
    2*(∑ i ∈ I,w i)*(∑ i ∈ I,w i*x i^2)-2*(∑ i ∈ I,w i*x i)^2 := by
  have e (i j) : w i*w j*(x i-x j)^2 =
      w i*x i^2*w j + w i*(w j*x j^2) - (2*(w i*x i))*(w j*x j) := by ring
  simp_rw [e,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  rw [← mul_sum]
  ring

-- The sum is over ordered pairs. Diagonal terms vanish and each unordered
-- pair occurs twice. Neither normalizing nor dividing by the mass is needed.
theorem variance_bound (I : Finset ι) (w s : ι → ℝ) (p : ι → P) (c : P)
    (pos : ∀ i ∈ I, 0 ≤ w i) (hit : ∀ i ∈ I, d (p i) c ≤ s i) :
    ∑ i ∈ I, ∑ j ∈ I, w i*w j*d (p i) (p j) ≤
    2*(∑ i ∈ I,w i)*(∑ i ∈ I,w i*s i) := by
  let x := fun i => (p i).1-c.1
  let y := fun i => (p i).2-c.2
  have e (i j) : d (p i) (p j) = (x i-x j)^2+(y i-y j)^2 := by unfold d x y; ring
  have h : (∑ i ∈ I,w i*x i^2)+(∑ i ∈ I,w i*y i^2) ≤ ∑ i ∈ I,w i*s i := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hit _ hi) (pos _ hi)
  simp_rw [e,mul_add,sum_add_distrib,coord_variance]
  linarith only [mul_le_mul_of_nonneg_left h (sum_nonneg pos),
    sq_nonneg (∑ i ∈ I,w i*x i),sq_nonneg (∑ i ∈ I,w i*y i)]

theorem three_anchor {p q r c : P} {s : ℝ}
    (a : d p c ≤ 25*s) (b : d q c ≤ s) (f : d r c ≤ 25*s) :
    6*d p q + 6*d q r + d p r ≤ 448*s := by
  unfold d at *
  linarith only [a,b,f,sq_nonneg (p.1+6*q.1+r.1-8*c.1),sq_nonneg (p.2+6*q.2+r.2-8*c.2)]

#print axioms variance_bound
#print axioms three_anchor
end DiskCover
