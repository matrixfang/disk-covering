import DiskCovering.N22.Classification.ReduceAfter13
import DiskCovering.N22.Classification.Tables.Forest13Batch003

namespace DiskCover.TwentyTwo
open Plantri
theorem no13 : Ban22 13 cutoff := by
  intro g d sz f
  exact no13_of_closed Tree13.Cert13_122.done d sz f

theorem onlyTwo {t : ℝ} (le : t ≤ cutoff) (imp : Improvement 22 t) :
    ∃ g : Mesh 22, Disk g ∧ g.v = Finset.univ ∧ (g.b.card = 14 ∨ g.b.card = 15) ∧ FeasibleBelow t g :=
  onlyTwo_of_ban no13 le imp

theorem finishTwo (b14 : Ban22 14 (candidate^2)) (b15 : Ban22 15 (candidate^2)) :
    IsLeast radii candidate := by
  refine ⟨exactMem,?_⟩
  rintro u ⟨hu,z,h⟩
  by_contra! lt
  have e : u^2 < candidate^2 := by nlinarith
  obtain ⟨g,d,_,b,f⟩ := onlyTwo candidateCut ⟨z,u^2,e,h⟩
  exact b.elim (fun k => b14 d k f) (fun k => b15 d k f)

end DiskCover.TwentyTwo
