import DiskCovering.Geometry.Extrema

namespace DiskCover
variable {n : ℕ}

noncomputable def offset (u v : P) : ℝ := (sq v - sq u) * (1/2)

theorem bisect (p u v : P) : dot (v-u) p = offset u v ↔ d p u = d p v := by
  simp only [dot,Prod.fst_sub,Prod.snd_sub,offset,sq,d]
  constructor <;> intro h <;> linarith only [h]

-- Homogeneous coordinates of the intersection of two lines.
def num (a b : P) (u v : ℝ) : P := (u*b.2-v*a.2,v*a.1-u*b.1)
def scaled (q : P) (w : ℝ) (x : P) : ℝ :=
  (q.1-w*x.1)^2 + (q.2-w*x.2)^2

def vertex (c : Layout n) (s : ℝ) (a b : P) (u v : ℝ) : Prop :=
  let w := cross a b
  let q := num a b u v
  w ≠ 0 → sq q < w^2 → ∃ i, scaled q w (c i) ≤ s*w^2

private theorem scale_id (q : P) (w : ℝ) (hw : w ≠ 0) :
    let p : P := (q.1/w,q.2/w)
    sq p * w^2 = sq q ∧ ∀ x, d p x * w^2 = scaled q w x := by
  dsimp only [sq,d,scaled]
  constructor
  · field_simp
  · intro x
    field_simp

theorem vertex_iff (c : Layout n) (s : ℝ) (a b : P) (u v : ℝ) :
    vertex c s a b u v ↔
    (cross a b ≠ 0 → ∀ p, sq p < 1 → dot a p = u → dot b p = v → ∃ i, d p (c i) ≤ s) := by
  let w := cross a b
  let q := num a b u v
  let y : P := (q.1/w,q.2/w)
  constructor
  · intro ok hw p hp hu hv
    have e : y = p := by
      apply Prod.ext
      · change q.1 / w = p.1
        apply (div_eq_iff hw).mpr
        rw [show q = num a b u v from rfl, ← hu, ← hv]
        simp only [num,cross,dot]
        ring
      · change q.2 / w = p.2
        apply (div_eq_iff hw).mpr
        rw [show q = num a b u v from rfl, ← hu, ← hv]
        simp only [num,cross,dot]
        ring
    have h := scale_id q w hw
    change sq y * w^2 = sq q ∧ ∀ x, d y x * w^2 = scaled q w x at h
    rw [e] at h
    have pos : 0 < w^2 := sq_pos_of_ne_zero hw
    have hq : sq q < w^2 := by rw [← h.1]; exact mul_lt_of_lt_one_left pos hp
    obtain ⟨i,hi⟩ := ok hw hq
    exact ⟨i,(mul_le_mul_iff_left₀ pos).mp ((h.2 (c i)).trans_le hi)⟩
  intro ok hw hq
  have h := scale_id q w hw
  have pos : 0 < w^2 := sq_pos_of_ne_zero hw
  have hy : sq y < 1 := by
    apply (mul_lt_mul_iff_left₀ pos).mp
    rw [one_mul]
    exact h.1.trans_lt hq
  have hu : dot a y = u := by
    simp only [dot,y,q,num,w]
    field_simp
    unfold cross
    ring
  have hv : dot b y = v := by
    simp only [dot,y,q,num,w]
    field_simp
    unfold cross
    ring
  obtain ⟨i,hi⟩ := ok hw y hy hu hv
  exact ⟨i,(h.2 (c i)).symm.trans_le (mul_le_mul_of_nonneg_right hi pos.le)⟩

end DiskCover
