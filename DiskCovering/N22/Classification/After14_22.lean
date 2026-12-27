import DiskCovering.N22.Classification.FinalTopology22
import DiskCovering.N22.Classification.Tables.Forest14Batch006

namespace DiskCover.TwentyTwo
open Plantri Plantri.FixedRim

theorem topology14 {g : Mesh 22} (d : Disk g) (size : g.b.card = 14)
    (feas : FeasibleBelow (candidate^2) g) :
    ∃ (z : Layout 22) (r : ℝ) (u : ℕ → Fin 22) (θ : ℕ → ℝ) (L : List (Face 22)),
      r < candidate^2 ∧ (∀ i < 14, (u i).val = i) ∧ Arcs z r 14 u θ ∧ θ 14 = θ 0 + 2*Real.pi ∧
      Tree14.terminal = some L ∧ ∀ x ∈ L, meet z r x :=
  reduce14 Tree14.Cert14_200.done d size feas

theorem after14 (b : Tree15.Closed []) (last : Terminal22) :
    IsLeast radii candidate :=
  global_of_trees Tree14.Cert14_200.done b last

end DiskCover.TwentyTwo
