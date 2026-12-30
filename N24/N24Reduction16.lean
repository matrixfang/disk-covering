import OrbitTarget24
import N24Tree16
import N24Book16
import N24Reduce13
namespace DiskCover.TwentyFour
open Plantri Plantri.FixedRim TwentyOne Frontier Tree16
set_option maxHeartbeats 1600000

theorem reduce16 (root : Closed []) {g : Mesh 24} (d : Disk g)
    (size : g.b.card = 16) (feas : FeasibleBelow (Cover24.solution 114) g) :
    False := by
  have big := Project24B16.tightSpan
  have span : SpanBound (Cover24.solution 114) Project24B16.tightArc 10 :=
    ⟨big.pos,by linarith only [big.arc,candidateBelow],big.cap,by linarith only [big.gap,candidateBelow]⟩
  obtain ⟨h,m,σ,u,θ,y,r,iso,seq,small,f,arcs,lap,rot⟩ :=
    generate_best d feas span (by omega) (by omega)
  unfold layer at m
  have surf := liftSurface d iso m
  obtain ⟨bd,p⟩ := facts m
  rw [size] at bd p seq arcs lap rot
  have a : Arcs (y ∘ σ.symm) r 16 (σ ∘ u) θ := by simpa [Arcs] using arcs
  have wh := transfer iso f
  have origin : ∃ v, DiskCover.d (0,0) ((y ∘ σ.symm) v) ≤ r := by
    obtain ⟨v,hv⟩ := witness_covers d f (0,0) (by norm_num [D,sq])
    exact ⟨σ v,by simpa using hv⟩
  have bound : h.f.card ≤ 30 := by
    have t := face_le iso p
    have r' := face_budget d
    have k := Finset.card_le_univ g.v
    rw [Fintype.card_fin] at k
    omega
  have lt := small.trans candidateBelow
  have good : Tree16.Good h (y ∘ σ.symm) r (σ ∘ u) θ := by
    refine ⟨surf,bd,p,Tree16.align16 seq,a,lap,wh,lt,origin,
      rot _ (by exact fun _ v => v),?_,⟨g,σ,d,iso⟩,bound,?_⟩
    · intro G gm F fm j hj rev v same
      exact orbit (Tree16.book G gm F fm) lt wh a lap hj rev v same
    · intro L eq
      contradiction
  exact root good ⟨counted_nil,Equiv.refl _,fun _ _ => ⟨rfl,rfl⟩,by simp⟩
end DiskCover.TwentyFour
