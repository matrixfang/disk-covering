import DiskCovering.N21.Classification.Last13
import DiskCovering.N21.Classification.FaceCase
import DiskCovering.N21.Lower.ZoneResult
namespace Cover21
open DiskCover DiskCover.Plantri DiskCover.Plantri.FixedRim DiskCover.TwentyOne
open DiskCover.FaceProjection DiskCover.AngleDag Real

def NearCase (t : ℝ) : Prop :=
  ∃ (z : Layout 21) (s : ℝ) (u : ℕ → Fin 21) (θ : ℕ → ℝ),
    s < t ∧ (∀ i<21, (u i).val=i) ∧ Arcs z s 13 u θ ∧ θ 13=θ 0+2*π ∧
    Meets z u s Tight13.faces ∧ ∀ e ∈ Tight13.zone, Holds θ e

theorem confined21 {t : ℝ} (le : t ≤ limit) (imp : Improvement 21 t) : NearCase t := by
  obtain ⟨z,s,u,θ,lt,seq,a,lap,m⟩ := cases_meet (necessary13 le imp)
  unfold wheel13 at m
  rw [sameFaces] at m
  exact ⟨z,s,u,θ,lt,seq,a,lap,m,Tight13.confined (lt.trans_le le) a lap m⟩

theorem sufficientNear (lower : ¬ NearCase (solution 92)) :
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Layout 21, Covers c (r^2)} candidate :=
  goal_iff.mpr fun imp => lower (confined21 under_limit imp)

#print axioms confined21
#print axioms sufficientNear
end Cover21
