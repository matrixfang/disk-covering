import Best23
import Tree15
import Book15
import ReduceAfter13
namespace DiskCover.Independent23
open Plantri Plantri.FixedRim TwentyOne Frontier Tree15
set_option maxHeartbeats 1600000

theorem fixed15 (root : Closed []) {g : Mesh 23} (d : Disk g)
    (size : g.b.card = 15) {y : Layout 23} {r : ℝ} (lt : r < cutoff) (w : Witness g y r) :
    ∃ (z : Layout 23) (u : ℕ → Fin 23) (θ : ℕ → ℝ) (L : List (Face 23)),
      r < cutoff ∧ (∀ i < 15, (u i).val = i) ∧ Arcs z r 15 u θ ∧ θ 15 = θ 0 + 2*Real.pi ∧
      Tree15.terminal = some L ∧ ∀ x ∈ L, meet z r x := by
  have span := span23
  obtain ⟨h,m,σ,u,θ,iso,seq,small,f,arcs,lap,rot⟩ :=
    bestSame d lt w span (by omega) (by omega)
  unfold layer at m
  have surf := liftSurface d iso m
  obtain ⟨bd,p⟩ := facts m
  rw [size] at bd p seq arcs lap rot
  have a : Arcs (y ∘ σ.symm) r 15 (σ ∘ u) θ := by simpa [Arcs] using arcs
  have wh := transfer iso f
  have origin : ∃ v, DiskCover.d (0,0) ((y ∘ σ.symm) v) ≤ r := by
    obtain ⟨v,hv⟩ := witness_covers d f (0,0) (by norm_num [D,sq])
    exact ⟨σ v,by simpa using hv⟩
  have bound : h.f.card ≤ 29 := by
    have t := face_le iso p
    have r' := face_budget d
    have k := Finset.card_le_univ g.v
    rw [Fintype.card_fin] at k
    omega
  by_contra bad
  have good : Tree15.Good h (y ∘ σ.symm) r (σ ∘ u) θ := by
    refine ⟨surf,bd,p,Tree15.align15 seq,a,lap,wh,small,origin,
      rot _ (by exact fun _ v => v),?_,⟨g,σ,d,iso⟩,bound,?_⟩
    · intro G gm F fm j hj rev v same
      exact orbit (Tree15.book G gm F fm) (small) wh a lap hj rev v same
    · rintro L eq ⟨τ,fix,seen⟩
      have align := Tree15.align15 (u:=σ ∘ u) seq
      have ar : Arcs ((y ∘ σ.symm) ∘ τ) r 15 (σ ∘ u) θ := by
        intro i hi
        obtain ⟨_,e,m,l⟩ := align i hi
        have t : τ ((σ ∘ u) i) = (σ ∘ u) i := l ▸ (fix e m).1
        refine ⟨(a i hi).1, ?_⟩
        intro x hx
        rw [Function.comp_apply, t]
        exact (a i hi).2 x hx
      apply bad
      refine ⟨_,σ ∘ u,θ,L,small,seq,ar,lap,eq,?_⟩
      intro x xm
      obtain ⟨w,mw,sub⟩ := passes (seen x (List.mem_toFinset.mpr xm))
      obtain ⟨v,vd,h1,h2,h3⟩ := wh.2 w mw
      have q : ∀ i, (i=x.1 ∨ i=x.2.1 ∨ i=x.2.2) →
          DiskCover.d v (((y ∘ σ.symm) ∘ τ) i) ≤ r := by
        intro i hi
        rw [Function.comp_apply]
        rcases sub i hi with e|e|e
        · rw [e]; exact h1
        · rw [e]; exact h2
        · rw [e]; exact h3
      exact ⟨v,vd,q _ (.inl rfl),q _ (.inr (.inl rfl)),q _ (.inr (.inr rfl))⟩
  exact root good ⟨counted_nil,Equiv.refl _,fun _ _ => ⟨rfl,rfl⟩,by simp⟩
#print axioms fixed15
end DiskCover.Independent23
