import Endpoint
import FixedStart
import OrbitTarget24
import N24Tree15
import FaceBudget
import WitnessCover
import Start21
namespace DiskCover.TwentyFour
open Plantri Plantri.FixedRim TwentyOne Frontier Tree15
set_option maxHeartbeats 1600000

theorem endpoint15 (bookProof : ∀ G ∈ Tree15.ordinary, ∀ F ∈ G, Project24B15.Excluded F)
    (root : Closed []) {g : Mesh 24} (d : Disk g)
    (size : g.b.card = 15) {y : Layout 24} {r : ℝ} (le : r ≤ Cover24.solution 114) (f : Witness g y r) :
    ∃ v φ, Cover24.ExactFrame y v φ := by
  have span := Project24B15.tightSpan
  obtain ⟨h,m,σ,u,θ,iso,seq,small,_,arcs,lap,rot⟩ :=
    generate_fixed d (lt_of_le_of_lt le candidateBelow) f span (by omega) (by omega)
  unfold layer at m
  have surf := liftSurface d iso m
  obtain ⟨bd,p⟩ := facts m
  rw [size] at bd p seq arcs lap rot
  have a : Arcs (y ∘ σ.symm) r 15 (σ ∘ u) θ := by simpa [Arcs] using arcs
  have wh := transfer iso f
  have origin : ∃ v, DiskCover.d (0,0) ((y ∘ σ.symm) v) ≤ r := by
    obtain ⟨v,hv⟩ := witness_covers d f (0,0) (by norm_num [D,sq])
    exact ⟨σ v,by simpa using hv⟩
  have bound : h.f.card ≤ 31 := by
    have t := face_le iso p
    have r' := face_budget d
    have k := Finset.card_le_univ g.v
    rw [Fintype.card_fin] at k
    omega
  have lt := small
  by_cases hit : ∃ j < 15, ∃ rev : Bool, ∃ v : ℕ → Fin 24,
      (∀ i < 15, v i = (σ ∘ u) (index24 15 j rev i)) ∧ Project24B15.Occurs h v Tight24.faces
  · obtain ⟨j,hj,rev,v,same,occ⟩ := hit
    obtain ⟨v',φ,e⟩ := targetOrbitEq le wh a lap hj rev v same occ
    exact ⟨σ.symm ∘ v',φ,Cover24.pullFrame σ.symm e⟩
  exfalso
  have good : Tree15.Good h (y ∘ σ.symm) r (σ ∘ u) θ := by
    refine ⟨surf,bd,p,Tree15.align15 seq,a,lap,wh,lt,origin,
      rot _ (by exact fun _ v => v),?_,⟨g,σ,d,iso⟩,bound,?_⟩
    · intro G gm F fm j hj rev v same
      rcases List.mem_cons.mp gm with rfl|gm
      · have eq : F = Tight24.faces := List.mem_singleton.mp fm
        subst F
        exact fun occ => hit ⟨j,hj,rev,v,same,occ⟩
      exact orbit (bookProof G gm F fm) lt wh a lap hj rev v same
    · intro L eq
      contradiction
  exact root good ⟨counted_nil,Equiv.refl _,fun _ _ => ⟨rfl,rfl⟩,by simp⟩
#print axioms endpoint15
end DiskCover.TwentyFour
