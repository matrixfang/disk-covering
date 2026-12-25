import DiskCovering.N11.Lower.Stress
namespace DiskCover.Plantri.Grid
open Real
noncomputable section

def Aligned (X : Frame11) : Prop :=
  X.rim 6 = pt 0 ∧ ∀ j, d (X.rim j) (pt (refAngle j * unit)) ≤ 1/1000000

def rotateFrame (t : ℕ → ℝ) (z : Layout 11) (p : ℕ → P) : Frame11 where
  rim j := pt (t j-t 6)
  face i := Force.turn (t 6) (p i)
  center i := Force.turn (t 6) (z i)

theorem rotated_sq (t : ℕ → ℝ) (z : Layout 11) (p : ℕ → P) (i : Fin 51) :
    sq ((rotateFrame t z p).vec i) = d (src t p i) (z (dst i)) := by
  have sub (a b : P) : sq (a-b) = d a b := rfl
  unfold Frame11.vec
  rw [sub,← Force.turn_d (t 6) (src t p i)]
  unfold src rotateFrame
  dsimp
  split <;> simp_all [Force.turn_pt]

theorem near_grid {a b : ℝ} {p : P} (lo : d p (pt b) ≤ 1/1000000)
    (h : |a-b| ≤ 30000*unit) : d p (pt a) ≤ 1/2500 := by
  have hab : |a-b| ≤ 19/1000 := by unfold unit at h; linarith [pi_lt_d2]
  have m := Real.abs_sin_le_abs (x:=(a-b)/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at m
  have v := sq_le_sq.mpr (m.trans (by linarith : |a-b| / 2 ≤ |(19/2000:ℝ)|))
  have c := cos_two_mul ((a-b)/2)
  rw [show 2*((a-b)/2) = a-b by ring] at c
  have l := chord_length b (a-b)
  rw [show b+(a-b) = a by ring] at l
  have u : d (pt b) (pt a) ≤ (19/1000:ℝ)^2 := by
    linarith [sin_sq_add_cos_sq ((a-b)/2)]
  unfold d at *
  linarith [sq_nonneg (19*(p.1-(pt b).1)-((pt b).1-(pt a).1)),
    sq_nonneg (19*(p.2-(pt b).2)-((pt b).2-(pt a).2))]

theorem zone_lower {X : Frame11} {s r : ℝ} {t : ℕ → ℝ} {p : ℕ → P} {z : Layout 11}
    (cert : Stress X s) (align : Aligned X) (zone : Zone t)
    (hits : ∀ i : Fin 51, d (src t p i) (z (dst i)) ≤ r) : s ≤ r := by
  by_contra! h
  apply local_lower (Y:=rotateFrame t z p) cert
  · intro j
    simp only [rotateFrame,pt,sq]
    linarith [sin_sq_add_cos_sq (t j-t 6)]
  · rw [align.1]
    change pt (t 6-t 6) = pt 0
    rw [sub_self]
  · exact fun j => near_grid (align.2 j) (zone j)
  intro i
  rw [rotated_sq]
  exact (hits i).trans_lt h
#print axioms zone_lower
end
end DiskCover.Plantri.Grid
