import Extrema
namespace DiskCover.Independent23.Stress
open Finset
noncomputable section

def dot (a b : P) := a.1*b.1+a.2*b.2
def loss (a v : P) := -2*dot a v
def budget : ℝ := 59/1000*(6/125:ℝ)^2
def rod (w : ℝ) (a v : P) := (w-4*budget)*sq v + 4*w*(loss a v)^2
def rim (p u : P) (l : ℝ) := (dot p u)^2/10 - (l+(6/125:ℝ)^2/40)*sq u

theorem expansion (a v : P) : sq (a+v) = sq a + sq v - loss a v := by
  simp [sq,loss,dot]; ring

theorem rodGap {a v : P} {w : ℝ} (hw : 4*budget < w)
    (better : sq (a+v) < sq a) (h : w * loss a v ≤ budget) :
    rod w a v < w * loss a v := by
  rw [expansion] at better
  have hn : 0 ≤ sq v := by unfold sq; positivity
  unfold rod
  nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ loss a v by linarith),
    mul_pos (sub_pos.mpr hw) (show 0 < loss a v - sq v by linarith)]

theorem rimGap {p u : P} (l : ℝ) (onCircle : sq (p+u) = sq p)
    (small : sq u ≤ (6/125:ℝ)^2) : rim p u l ≤ -(l*sq u) := by
  rw [expansion] at onCircle
  unfold loss at onCircle
  have e : dot p u = -sq u/2 := by linarith
  unfold rim
  rw [e]
  have hn : 0 ≤ sq u := by unfold sq; positivity
  nlinarith [mul_le_mul_of_nonneg_left small hn]

variable {E B : Type} [Fintype E] [Nonempty E] [Fintype B]
def energy (w : E → ℝ) (l : B → ℝ) (a v : E → P) (p u : B → P) :=
  (∑ i, rod (w i) (a i) (v i)) + ∑ j, rim (p j) (u j) (l j)

theorem exclude {w : E → ℝ} {l : B → ℝ} {a v : E → P} {p u : B → P}
    (pos : ∀ i, 4*budget < w i)
    (loads : ∀ j, 0 ≤ l j) (total : ∑ j, l j ≤ 59/1000)
    (balance : (∑ i, w i * loss (a i) (v i)) = ∑ j, l j * sq (u j))
    (psd : 0 ≤ energy w l a v p u)
    (onCircle : ∀ j, sq (p j + u j) = sq (p j))
    (small : ∀ j, sq (u j) ≤ (6/125:ℝ)^2)
    :
    ¬ ∀ i, sq (a i + v i) < sq (a i) := by
  intro h
  have bound : ∑ i, w i * loss (a i) (v i) ≤ budget := by
    rw [balance]
    calc
      _ ≤ ∑ j, l j * (6/125:ℝ)^2 :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (small j) (loads j)
      _ ≤ budget := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right total (by positivity)
  have cap (i) : w i * loss (a i) (v i) ≤ budget := by
    apply le_trans _ bound
    apply single_le_sum (f := fun j => w j * loss (a j) (v j)) _ (mem_univ i)
    intro j _
    have hj := h j
    rw [expansion] at hj
    have hn : 0 ≤ sq (v j) := by unfold sq; positivity
    exact mul_nonneg (le_trans (by unfold budget; positivity) (pos j).le) (by linarith)
  have r : (∑ i, rod (w i) (a i) (v i)) < ∑ i, w i * loss (a i) (v i) :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
      rodGap (pos i) (h i) (cap i)
  have b : (∑ j, rim (p j) (u j) (l j)) ≤ ∑ j, -(l j * sq (u j)) :=
    sum_le_sum fun j _ => rimGap _ (onCircle j) (small j)
  rw [sum_neg_distrib] at b
  unfold energy at psd
  linarith
#print axioms exclude
end
end DiskCover.Independent23.Stress
