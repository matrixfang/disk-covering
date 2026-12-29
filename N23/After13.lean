import ReduceAfter13
import Cert13_009

namespace DiskCover.Independent23
open Plantri
theorem no13 : Ban23 13 cutoff := by
  intro g d sz f
  exact no13_of_closed Tree13.Cert13_009.done d sz f

theorem onlyTwo {t : ℝ} (le : t ≤ cutoff) (imp : Improvement 23 t) :
    ∃ g : Mesh 23, Disk g ∧ g.v = Finset.univ ∧ (g.b.card = 14 ∨ g.b.card = 15) ∧ FeasibleBelow t g :=
  onlyTwo_of_ban no13 le imp

#print axioms no13
#print axioms onlyTwo
end DiskCover.Independent23
