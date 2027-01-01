import OrbitTarget24
import N24Tree14
import FaceBudget
import WitnessCover
import Start21
namespace DiskCover.TwentyFour
open Plantri Plantri.FixedRim TwentyOne Frontier Tree14
set_option maxHeartbeats 1600000

theorem endpoint14 (bookProof : ∀ G ∈ Tree14.ordinary, ∀ F ∈ G, Project24B14.Excluded F)
    (root : Closed []) {g : Mesh 24} (d : Disk g)
    (size : g.b.card = 14) (feas : FeasibleBelow cutoff g) :
    False := by
  have span := Project24B14.tightSpan
  obtain ⟨h,m,σ,u,θ,y,r,iso,seq,small,f,arcs,lap,rot⟩ :=
    generate_best d feas span (by omega) (by omega)
  unfold layer at m
  have surf := liftSurface d iso m
  obtain ⟨bd,p⟩ := facts m
  rw [size] at bd p seq arcs lap rot
  have a : Arcs (y ∘ σ.symm) r 14 (σ ∘ u) θ := by simpa [Arcs] using arcs
  have wh := transfer iso f
  have origin : ∃ v, DiskCover.d (0,0) ((y ∘ σ.symm) v) ≤ r := by
    obtain ⟨v,hv⟩ := witness_covers d f (0,0) (by norm_num [D,sq])
    exact ⟨σ v,by simpa using hv⟩
  have bound : h.f.card ≤ 32 := by
    have t := face_le iso p
    have r' := face_budget d
    have k := Finset.card_le_univ g.v
    rw [Fintype.card_fin] at k
    omega
  have lt := small
  have good : Tree14.Good h (y ∘ σ.symm) r (σ ∘ u) θ := by
    refine ⟨surf,bd,p,Tree14.align14 seq,a,lap,wh,lt,origin,
      rot _ (by exact fun _ v => v),?_,⟨g,σ,d,iso⟩,bound,?_⟩
    · intro G gm F fm j hj rev v same
      exact orbit (bookProof G gm F fm) lt wh a lap hj rev v same
    · intro L eq
      contradiction
  exact root good ⟨counted_nil,Equiv.refl _,fun _ _ => ⟨rfl,rfl⟩,by simp⟩
#print axioms endpoint14
end DiskCover.TwentyFour
