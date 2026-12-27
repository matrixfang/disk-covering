import DiskCovering.N22.Lower.Gap22
import DiskCovering.N22.Classification.Reduce22

namespace DiskCover.TwentyTwo.Stress
open Real Disk8.Wheel Plantri Plantri.FixedRim
noncomputable section

def phase (t : ℝ) (i : ℕ) := t + (↑(i/2) : ℝ)*tau + (↑(i%2) : ℝ)*(2*β)
def Window (t : ℝ) (u : ℕ → ℝ) :=
  ∀ i j : ℕ, i < 14 → j < 14 →
    let l := phase t j + (if j < i then 2*π else 0) - phase t i + (u j-u i)
    0 ≤ l ∧ l ≤ ((↑(if j < i then j+14-i else j-i)):ℝ)*0.51271

theorem window {z : Layout 22} {r : ℝ} {u : ℕ → Fin 22} {θ : ℕ → ℝ}
    (small : r < cutoff) (ar : Arcs z r 14 u θ) (lap : θ 14 = θ 0+2*π) :
    Window (θ 0) (fun i => θ i-phase (θ 0) i) := by
  have mono : ∀ i j : ℕ, i ≤ j → j ≤ 14 → θ i ≤ θ j := by
    intro i j le last
    induction j, le using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (ar j (by omega)).1
  have diff (i j : ℕ) (le : i ≤ j) (last : j ≤ 14) :
      θ j-θ i ≤ ((j:ℝ)-i)*0.51271 := by
    have m := span_sum span22 small ar le last
    have p : arc22 ≤ 0.51271 := by unfold arc22 Grid.unit; linarith [pi_lt_d20]
    have k : (i:ℝ) ≤ j := by exact_mod_cast le
    linarith [mul_le_mul_of_nonneg_left p (sub_nonneg.mpr k)]
  intro i j hi hj
  dsimp
  by_cases h : j < i
  · simp only [ite_eq_left h,Nat.cast_sub (by omega : i ≤ j+14),Nat.cast_add,Nat.cast_ofNat]
    constructor
    · linarith [mono 0 j (by omega) (by omega),mono i 14 (by omega) le_rfl]
    · have a := diff i 14 (by omega) le_rfl
      have b := diff 0 j (by omega) (by omega)
      norm_num at a b
      linarith
  simp only [ite_eq_right h,Nat.cast_sub (by omega : i ≤ j)]
  constructor <;> linarith [mono i j (by omega) (by omega),diff i j (by omega) (by omega)]

theorem moved {x t : ℝ} {u : ℕ → ℝ} {i j : ℕ} (h :
    phase t j + (if j < i then 2*π else 0) - phase t i = x) :
    motion (phase t i+x) (u j) = motion (phase t j) (u j) := by
  rw [← h,add_sub_cancel]
  split
  · simp [motion,add_right_comm (phase t j) (2*π)]
  simp
end
end DiskCover.TwentyTwo.Stress
