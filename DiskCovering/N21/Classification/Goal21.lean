import DiskCovering.N21.Upper.Realized21
import DiskCovering.Reduction.Improvement

namespace Cover21
open DiskCover DiskCover.Plantri Real

theorem square : candidate^2 = solution 92 :=
  sq_sqrt (by linarith [(rangeSq root).1])

theorem nonneg : 0 ≤ candidate := sqrt_nonneg _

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

end Cover21
