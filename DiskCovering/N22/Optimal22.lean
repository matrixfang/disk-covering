import DiskCovering.N22.Unique22

/-! Preserve the original optimality API, now derived from the equality case. -/
namespace DiskCover.TwentyTwo
open Real

theorem optimal22 : IsLeast radii candidate :=
  Direct.optimal22

theorem lowerSharp22 {c : Layout 22} {r : ℝ} (hr : 0 ≤ r) (cov : Covers c (r^2)) :
    candidate ≤ r :=
  optimal22.2 ⟨hr,c,cov⟩

theorem squareLower22 {c : Layout 22} {s : ℝ} (cov : Covers c s) : candidate^2 ≤ s :=
  Direct.squareLower22 cov

theorem value22 : R = 1 / √(32*cos (π/7)^4 - 8*cos (π/7)^2 + 1) := by
  rw [attained.unique optimal22]
  unfold candidate
  ring_nf

theorem global22 :
    Covers ring22 (candidate^2) ∧
    ∀ (c : Layout 22) (s : ℝ), Covers c s → candidate^2 ≤ s :=
  ⟨exactUpper,fun _ _ h => squareLower22 h⟩

theorem explicit22 :
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ z : Fin 22 → ℝ × ℝ,
      ∀ x y : ℝ, x^2+y^2 ≤ 1 → ∃ i : Fin 22,
        (x-(z i).1)^2+(y-(z i).2)^2 ≤ r^2}
      (1 / √(32*cos (π/7)^4 - 8*cos (π/7)^2 + 1)) :=
  Direct.explicit22

theorem decimal22 : 0.2532514598350923 < R ∧ R < 0.2532514598350924 := by
  rw [attained.unique optimal22]
  exact Direct.candBound

end DiskCover.TwentyTwo
