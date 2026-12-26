import DiskCovering.N21.Upper.Realized21
import DiskCovering.N21.Classification.Local21
import DiskCovering.N21.Classification.Bracket21

namespace Cover21
open DiskCover DiskCover.Plantri DiskCover.TwentyOne Real
attribute [local irreducible] localCat
set_option maxRecDepth 8192

theorem square : candidate^2 = solution 92 :=
  sq_sqrt (by linarith [(rangeSq root).1])

theorem nonneg : 0 ≤ candidate := sqrt_nonneg _

theorem upper_exact : R ≤ candidate := attained.2 ⟨nonneg,_,realized⟩

theorem reducedWith (book : FaceProjection.Book) :
    ImprovementPreserved (catalogue book) (solution 92) := by
  apply screened_preserved
  rw [← square]
  unfold limit
  nlinarith only [interval.2,nonneg]

#print axioms reducedWith
theorem reduced : ImprovementPreserved localCat (solution 92) := by
  apply local_preserved
  rw [← square]
  unfold limit
  nlinarith only [interval.2,nonneg]

theorem goal_iff :
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Layout 21, Covers c (r^2)} candidate ↔
    ¬ Improvement 21 (solution 92) := by
  constructor
  · rintro opt ⟨z,s,lt,w⟩
    obtain ⟨i,hi⟩ := w (0,0) (by simp [D,DiskCover.sq])
    have pos : 0 ≤ s := le_trans (by unfold DiskCover.d; positivity) hi
    have b := opt.2 (show √s ∈ {r : ℝ | 0 ≤ r ∧ ∃ c : Layout 21, Covers c (r^2)} from
      ⟨sqrt_nonneg _,z,by rw [sq_sqrt pos]; exact w⟩)
    exact lt.not_ge (by rw [← square,← sq_sqrt pos]; exact pow_le_pow_left₀ nonneg b 2)
  intro no
  refine ⟨⟨nonneg,_,realized⟩,?_⟩
  rintro r ⟨hr,c,w⟩
  by_contra! lt
  exact no ⟨c,r^2,by rw [← square]; nlinarith only [hr,lt],w⟩

theorem sufficient (exclude : ∀ g ∈ localCat, ¬FeasibleBelow (solution 92) g) :
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Layout 21, Covers c (r^2)} candidate :=
  goal_iff.mpr (reduced.exclude exclude)

#print axioms upper_exact
#print axioms reduced
#print axioms goal_iff
#print axioms sufficient
end Cover21
