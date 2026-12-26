import DiskCovering.N21.Classification.Layer21
namespace DiskCover
open Plantri Plantri.FixedRim Real

theorem commonChord {p q t : P} {a b k : ℝ} (hp : sq p = 1) (hq : sq q = 1)
    (u : d p t ≤ a) (v : d q t ≤ a) (h : sq t ≤ b) (hk : 2 ≤ k) :
    d p q ≤ 4 - 2*k + 2*k*a + (k^2-2*k)*b := by
  have pos : 0 ≤ k := by linarith
  have coef : 0 ≤ k^2-2*k := by nlinarith
  have l := mul_le_mul_of_nonneg_left u pos
  have r := mul_le_mul_of_nonneg_left v pos
  have c := mul_le_mul_of_nonneg_left h coef
  unfold sq at hp hq c
  unfold d at l r ⊢
  linarith only [l,r,c,hp,hq,congrArg (k*·) hp,congrArg (k*·) hq,
    sq_nonneg (p.1+q.1-k*t.1),sq_nonneg (p.2+q.2-k*t.2)]

variable {n : ℕ} {h : Mesh n} {z : Layout n} {s : ℝ}

def together (A : Finset (Face n)) (v i j : Fin n) : Bool :=
  decide (∃ f ∈ A, v ∈ [f.1,f.2.1,f.2.2] ∧ i ∈ [f.1,f.2.1,f.2.2] ∧ j ∈ [f.1,f.2.1,f.2.2])

theorem common_origin (w : Witness h z s) {v i j : Fin n}
    (c : d (0,0) (z v) ≤ s) {A} (sub : A ⊆ h.f) (m : together A v i j)
    {p q : P} (hp : sq p = 1) (hq : sq q = 1)
    (a : d p (z i) ≤ s) (b : d q (z j) ≤ s) :
    d p q ≤ 4 - 2*(362/100) + (362/100)^2*(4*s) := by
  unfold together at m
  obtain ⟨f,r,hv,hi,hj⟩ := of_decide_eq_true m
  obtain ⟨t,_,x,y,u⟩ := w.2 _ (sub r)
  have hit (l) (hl : l ∈ [f.1,f.2.1,f.2.2]) : d t (z l) ≤ s := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl <;> assumption
  have e : sq t ≤ 4*s := by simpa [d,sq] using diameter_sq (hit _ hv) c
  linarith only [commonChord hp hq (diameter_sq a (hit _ hi)) (diameter_sq b (hit _ hj)) e
    (by norm_num : (2:ℝ) ≤ 362/100)]

#print axioms commonChord
#print axioms common_origin
end DiskCover
