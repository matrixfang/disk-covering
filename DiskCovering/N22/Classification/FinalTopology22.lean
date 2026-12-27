import DiskCovering.N22.Classification.Reduction14
import DiskCovering.N22.Classification.Reduction15
import DiskCovering.N22.Classification.After13

namespace DiskCover.TwentyTwo
open Plantri Plantri.FixedRim

def Terminal22 : Prop :=
  ∀ (z : Layout 22) (r : ℝ) (u : ℕ → Fin 22) (θ : ℕ → ℝ) (L : List (Face 22)),
    r < candidate^2 → (∀ i < 14, (u i).val = i) → Arcs z r 14 u θ →
    θ 14 = θ 0 + 2*Real.pi → Tree14.terminal = some L → (∀ x ∈ L, meet z r x) → False

theorem ban15_of_tree (root : Tree15.Closed []) : Ban22 15 (candidate^2) := by
  intro g d size feas
  obtain ⟨_,_,_,_,_,_,_,_,_,e,_⟩ := reduce15 root d size feas
  cases e

theorem global_of_trees (a : Tree14.Closed []) (b : Tree15.Closed []) (last : Terminal22) :
    IsLeast radii candidate := by
  refine finishTwo ?_ (ban15_of_tree b)
  intro g d size feas
  obtain ⟨z,r,u,θ,L,lt,seq,ar,lap,e,m⟩ := reduce14 a d size feas
  exact last z r u θ L lt seq ar lap e m

end DiskCover.TwentyTwo
