import End14
import End15
import End16
import N24Reduce13
namespace Cover24.Micro
open DiskCover DiskCover.TwentyFour DiskCover.Plantri
set_option maxRecDepth 32000

/-- Compare squared radii directly, with the W1041 pruning in Walk13. -/
theorem globalFrame
    (r13 : Tree13.Closed [])
    (r14 : Tree14.Closed []) (r15 : Tree15.Closed []) (r16 : Tree16.Closed [])
    (b14 : ∀ G ∈ Tree14.ordinary, ∀ F ∈ G, Project24B14.Excluded F)
    (b15 : ∀ G ∈ Tree15.ordinary, ∀ F ∈ G, Project24B15.Excluded F)
    (b16 : ∀ G ∈ Tree16.ordinary, ∀ F ∈ G, Project24B16.Excluded F)
    {z : Layout 24} {s : ℝ} (cov : Covers z s) :
    s ≤ solution 114 → ∃ v φ, ExactFrame z v φ := by
  intro le
  have small := lt_of_le_of_lt le candidateBelow
  obtain ⟨u,ne,strict,one,sub⟩ := prepare cov (small.trans (by norm_num [cutoff]))
  obtain ⟨g,du⟩ := dualization 24 z u ne strict one
  have d := du.2.1
  have w := extract sub du
  have bounds := range24 d w small
  have f : FeasibleBelow cutoff g := ⟨z,s,small,w⟩
  rcases (show g.b.card = 13 ∨ g.b.card = 14 ∨ g.b.card = 15 ∨ g.b.card = 16 by omega)
      with size|size|size|size
  · exact (no13_of_closed r13 d size f).elim
  · exact (endpoint14 b14 r14 d size f).elim
  · exact endpoint15 b15 r15 d size le w
  · exact (endpoint16 b16 r16 d size f).elim

#print axioms globalFrame
end Cover24.Micro

namespace Cover24
open DiskCover Gap24 DiskCover.TwentyFour
theorem classifyFromCertificates
    (r13 : Tree13.Closed [])
    (r14 : Tree14.Closed []) (r15 : Tree15.Closed []) (r16 : Tree16.Closed [])
    (b14 : ∀ G ∈ Tree14.ordinary, ∀ F ∈ G, Project24B14.Excluded F)
    (b15 : ∀ G ∈ Tree15.ordinary, ∀ F ∈ G, Project24B15.Excluded F)
    (b16 : ∀ G ∈ Tree16.ordinary, ∀ F ∈ G, Project24B16.Excluded F)
    (z : Layout 24) :
    Covers z (solution 114) ↔ Normal (centers solution) z (solution 114) := by
  apply classify refBox refS coverRef
  intro cov
  obtain ⟨v,φ,h⟩ := Micro.globalFrame r13 r14 r15 r16 b14 b15 b16 cov le_rfl
  exact ⟨φ 0,fun i => v i.val,fun i hi => frameCenters h i hi⟩

#print axioms classifyFromCertificates
end Cover24
