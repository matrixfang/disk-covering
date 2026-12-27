import DiskCovering.N22.Classification.Reduce22

namespace DiskCover.TwentyTwo
noncomputable section
def radii := {r : ℝ | 0 ≤ r ∧ ∃ c : Layout 22, Covers c (r^2)}

-- Existence needs only a nonempty feasible set. Exact22 proves the sharp cover.
theorem existsMin : ∃ r, IsLeast radii r := by
  refine DiskCover.minimum_exists (U:=1) (c:=fun _ => (0,0)) (by norm_num) ?_
  intro p h
  refine ⟨0,?_⟩
  simpa [d] using (show p.1^2+p.2^2 ≤ 1 from h)
def R : ℝ := existsMin.choose
theorem attained : IsLeast radii R := existsMin.choose_spec
end
end DiskCover.TwentyTwo
