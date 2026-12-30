import Local24
import Realized24
import ForceBounds
import FaceProjection
namespace Cover24
open DiskCover DiskCover.Plantri DiskCover.Plantri.Grid DiskCover.AngleDag Real
set_option maxHeartbeats 1600000

theorem boundary_near {a b : ℝ} {p : P} (lo : d p (Plantri.pt b) ≤ 1/1000000)
    (h : |a-b| ≤ 74000*Grid.unit) : d p (Plantri.pt a) ≤ (6/125:ℝ)^2 := by
  have hab : |a-b| ≤ 47/1000 := by unfold Grid.unit at h; linarith [pi_lt_d2]
  have m := Real.abs_sin_le_abs (x:=(a-b)/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at m
  have v := sq_le_sq.mpr (m.trans (by linarith : |a-b| / 2 ≤ |(47/2000:ℝ)|))
  have c := cos_two_mul ((a-b)/2)
  rw [show 2*((a-b)/2) = a-b by ring] at c
  have l := chord_length b (a-b)
  rw [show b+(a-b) = a by ring] at l
  have u : d (Plantri.pt b) (Plantri.pt a) ≤ (47/1000:ℝ)^2 := by
    linarith [sin_sq_add_cos_sq ((a-b)/2)]
  unfold d at *
  linarith [sq_nonneg (47*(p.1-(Plantri.pt b).1)-((Plantri.pt b).1-(Plantri.pt a).1)),
    sq_nonneg (47*(p.2-(Plantri.pt b).2)-((Plantri.pt b).2-(Plantri.pt a).2))]

open DiskCover.Plantri.FixedRim DiskCover.FaceProjection
def activeFaces : Pattern := [[7, 8, 15], [6, 7, 15], [8, 9, 16], [8, 15, 16], [10, 16, 17], [11, 12, 17], [12, 17, 18], [13, 14, 18], [0, 1, 20], [2, 3, 21], [2, 20, 21], [4, 21, 22], [5, 6, 22], [6, 15, 22], [15, 16, 23], [15, 22, 23], [16, 17, 23], [17, 18, 23], [20, 21, 23], [21, 22, 23]]
def NearCase (t : ℝ) : Prop :=
  ∃ (z : Layout 24) (s : ℝ) (u : ℕ → Fin 24) (θ : ℕ → ℝ),
    s < t ∧ Arcs z s 15 u θ ∧ θ 15 = θ 0 + 2*π ∧
    Meets z u s activeFaces ∧ ∀ i : Fin 15, |θ i - θ 0 - ref i| ≤ 74000*Grid.unit

theorem aligned24 {θ : ℕ → ℝ} (zone : ∀ i : Fin 15, |θ i - θ 0 - ref i| ≤ 74000*Grid.unit)
    (i : Fin 15) : d (corners solution i) (Plantri.pt (θ i - θ 0)) ≤ (6/125:ℝ)^2 := by
  apply boundary_near _ (zone i)
  fin_cases i
  · exact along0 root
  · exact along1 root
  · exact along2 root
  · exact along3 root
  · exact along4 root
  · exact along5 root
  · exact along6 root
  · exact along7 root
  · exact along8 root
  · exact along9 root
  · exact along10 root
  · exact along11 root
  · exact along12 root
  · exact along13 root
  · exact along14 root
end Cover24
