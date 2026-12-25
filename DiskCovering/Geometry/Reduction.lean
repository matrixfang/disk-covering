import DiskCovering.Geometry.Lines
import DiskCovering.Geometry.Vertices

namespace DiskCover
variable {n : ℕ}

-- Only finite indices and polynomial comparisons in the input coordinates.
def Tests (c : Layout n) (s : ℝ) : Prop :=
  chord c s (perp axis) 0 ∧
  (∀ i, chord c s (perp (c i)) 0) ∧
  (∀ i j, i < j → chord c s (c j - c i) (offset (c i) (c j))) ∧
  (∀ i j k, i < j → j < k →
    vertex c s (c j - c i) (c k - c i) (offset (c i) (c j)) (offset (c i) (c k)))

private theorem norm_pos (a : P) (ha : a ≠ 0) : 0 < sq a := by
  by_contra! h
  apply ha
  unfold sq at h
  apply Prod.ext
  · change a.1 = 0
    nlinarith [sq_nonneg a.2]
  · change a.2 = 0
    nlinarith [sq_nonneg a.1]

private theorem radial (a p : P) (ha : a ≠ 0) (h : cross p a = 0) :
    0 < sq (perp a) ∧ dot (perp a) p = 0 := by
  have pos := norm_pos a ha
  simp only [sq,perp,dot,cross] at pos h ⊢
  constructor <;> linarith

private theorem sorted (c : Layout n) (p : P) (h : Triple c p) :
    ∃ i j k, i < j ∧ j < k ∧ cross (c j - c i) (c k - c i) ≠ 0 ∧
      d p (c i) = d p (c j) ∧ d p (c i) = d p (c k) := by
  obtain ⟨i,j,k,det,a,b⟩ := h
  have ij : i ≠ j := by rintro rfl; simp [cross] at det
  have ik : i ≠ k := by rintro rfl; simp [cross] at det
  have jk : j ≠ k := by rintro rfl; simp [cross,mul_comm] at det
  have e := a.symm.trans b
  rcases lt_or_gt_of_ne ij with h1|h1
  · rcases lt_or_gt_of_ne jk with h2|h2
    · exact ⟨i,j,k,h1,h2,det,a,b⟩
    rcases lt_or_gt_of_ne ik with h3|h3
    · refine ⟨i,k,j,h3,h2,?_,b,a⟩
      intro z
      apply det
      simp only [cross,Prod.fst_sub,Prod.snd_sub] at z ⊢
      linarith only [z]
    · refine ⟨k,i,j,h3,h1,?_,b.symm,e.symm⟩
      intro z
      apply det
      simp only [cross,Prod.fst_sub,Prod.snd_sub] at z ⊢
      linarith only [z]
  · rcases lt_or_gt_of_ne ik with h2|h2
    · refine ⟨j,i,k,h1,h2,?_,a.symm,e⟩
      intro z
      apply det
      simp only [cross,Prod.fst_sub,Prod.snd_sub] at z ⊢
      linarith only [z]
    rcases lt_or_gt_of_ne jk with h3|h3
    · refine ⟨j,k,i,h3,h2,?_,e,a.symm⟩
      intro z
      apply det
      simp only [cross,Prod.fst_sub,Prod.snd_sub] at z ⊢
      linarith only [z]
    · refine ⟨k,j,i,h3,h1,?_,e.symm,b.symm⟩
      intro z
      apply det
      simp only [cross,Prod.fst_sub,Prod.snd_sub] at z ⊢
      linarith only [z]

variable [NeZero n]

theorem covers_iff_tests (c : Layout n) (s : ℝ) : Covers c s ↔ Tests c s := by
  constructor
  · intro cov
    have all (a : P) (b : ℝ) : chord c s a b :=
      (chord_iff ..).mpr fun _ p hp _ => cov p hp.le
    exact ⟨all _ _, fun _ => all _ _, fun _ _ _ => all _ _,
      fun _ _ _ _ _ => (vertex_iff ..).mpr fun _ p hp _ _ => cov p hp.le⟩
  rintro ⟨base,dir,pairs,tri⟩
  apply (event_iff c s).mpr
  intro p ev
  rcases ev with ⟨hp,h⟩ | ⟨hp,h|h|h⟩
  · obtain ⟨i,j,k,ij,jk,det,e1,e2⟩ := sorted c p h
    exact (vertex_iff ..).mp (tri i j k ij jk) det p hp
      ((bisect ..).mpr e1) ((bisect ..).mpr e2)
  · obtain ⟨i,j,ne,e⟩ := h
    rcases lt_or_gt_of_ne (show i ≠ j from fun a => ne (congrArg c a)) with ij|ij
    · exact (chord_iff ..).mp (pairs i j ij) (norm_pos _ (sub_ne_zero.mpr ne.symm))
        p hp ((bisect ..).mpr e)
    · exact (chord_iff ..).mp (pairs j i ij) (norm_pos _ (sub_ne_zero.mpr ne))
        p hp ((bisect ..).mpr e.symm)
  · obtain ⟨pos,he⟩ := radial axis p (by simp [axis]) h
    exact (chord_iff ..).mp base pos p hp he
  · obtain ⟨i,ne,e⟩ := h
    obtain ⟨pos,he⟩ := radial _ p ne e
    exact (chord_iff ..).mp (dir i) pos p hp he

def Lower (n : ℕ) (t : ℝ) := ∀ c : Layout n, ∀ s, Covers c s → t ≤ s

theorem lower_iff (t : ℝ) :
    Lower n t ↔ ¬ ∃ (c : Layout n) (s : ℝ), s < t ∧ Tests c s := by
  constructor
  · rintro lower ⟨c,s,lt,ok⟩
    exact lt.not_ge (lower c s ((covers_iff_tests c s).mpr ok))
  intro h c s cov
  exact le_of_not_gt fun lt => h ⟨c,s,lt,(covers_iff_tests c s).mp cov⟩

#print axioms covers_iff_tests
#print axioms lower_iff
end DiskCover
