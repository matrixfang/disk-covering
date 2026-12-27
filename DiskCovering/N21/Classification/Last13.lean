import DiskCovering.N21.Classification.Exclude14
import DiskCovering.N21.Classification.After14
import DiskCovering.N21.Classification.Exclude12
import DiskCovering.N21.Classification.ThirteenBase
import DiskCovering.N21.Classification.ThirteenBook
import DiskCovering.N21.Classification.Reduce13
import DiskCovering.N21.Lower.ZoneBase

namespace Cover21
open DiskCover DiskCover.Plantri DiskCover.TwentyOne

theorem eliminated14 : Eliminated 21 14 limit := by
  intro g d w h
  exact B14Forest.noB14 d w h

end Cover21

namespace Cover21
open DiskCover DiskCover.Plantri DiskCover.Plantri.FixedRim DiskCover.TwentyOne

theorem eliminated12 : Eliminated 21 12 limit := by
  intro g d w h
  exact B12Forest.noB12 d w h

theorem only13 {t : ℝ} (le : t ≤ limit) (imp : Improvement 21 t) :
    ∃ g : Mesh 21, Disk g ∧ FeasibleBelow t g ∧ g.b.card=13 := by
  obtain ⟨g,d,f,h⟩ := onlyTwo eliminated14 le imp
  exact ⟨g,d,f,h.resolve_left (eliminated12.lower le d f)⟩

end Cover21

namespace Cover21
open DiskCover DiskCover.Plantri DiskCover.Plantri.FixedRim DiskCover.TwentyOne
open DiskCover.Frontier DiskCover.ProofDag Real Finset

/-- Remaining continuous feasibility constraints on a listed face set. -/
def ContinuousCase {n : ℕ} (B : ℕ) (L : List (Face n)) (t : ℝ) : Prop :=
  ∃ (z : Layout n) (s : ℝ) (u : ℕ → Fin n) (θ : ℕ → ℝ),
    s < t ∧ (∀ i<B, (u i).val=i) ∧ Arcs z s B u θ ∧ θ B=θ 0+2*π ∧
    ∀ x ∈ L, ∃ p : P, d p (z x.1) ≤ s ∧ d p (z x.2.1) ≤ s ∧ d p (z x.2.2) ≤ s

theorem continuous_of_embeds {n B : ℕ} {g : Mesh n} {u : ℕ → Fin n} {z : Layout n}
    {θ : ℕ → ℝ} {s t : ℝ} {L : List (Face n)}
    (lt : s<t) (w : Witness g z s) (seq : ∀ i<B, (u i).val=i)
    (arcs : Arcs z s B u θ) (lap : θ B=θ 0+2*π)
    (emb : embeds g (cycle n B) L.toFinset) : ContinuousCase B L t := by
  obtain ⟨σ,r,ok⟩ := emb
  refine ⟨z ∘ σ,s,u,θ,lt,seq,?_,lap,?_⟩
  · intro i hi
    have e := fixesCycle σ r (u i) ((seq i hi).trans_lt hi)
    simpa only [Function.comp_apply,e] using arcs i hi
  intro x m
  obtain ⟨y,h,q⟩ := passes (ok x (List.mem_toFinset.mpr m))
  obtain ⟨p,_,a,b,c⟩ := w.2 _ h
  have cover (v) (hv : v=x.1 ∨ v=x.2.1 ∨ v=x.2.2) : d p ((z ∘ σ) v) ≤ s := by
    rw [Function.comp_apply]
    rcases q v hv with e|e|e <;> rw [e] <;> assumption
  exact ⟨p,cover _ (by simp),cover _ (by simp),cover _ (by simp)⟩

set_option maxHeartbeats 1200000 in
theorem reach13 {t : ℝ} (le : t ≤ limit) (imp : Improvement 21 t)
    (done : Refuted B13Forest.verify []) :
    ∃ L ∈ B13Forest.finals, ContinuousCase 13 L t := by
  obtain ⟨g,d,w,size⟩ := only13 le imp
  have lower : SpanBound t cap 9 :=
    ⟨span.pos,(mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 4)).trans span.arc,
      span.cap,(mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 16)).trans span.gap⟩
  obtain ⟨h,m,σ,u,θ,y,r,iso,seq,small,f,arcs,lap,mark⟩ :=
    generate_best d w lower (by omega) (by omega)
  unfold layer at m
  have surf := liftSurface d iso m
  have map := transfer iso f
  obtain ⟨bd,p⟩ := facts m
  rw [size] at bd p seq arcs lap mark
  have a : Arcs (y ∘ σ.symm) r 13 (σ ∘ u) θ := by simpa [Arcs] using arcs
  have bound : h.f.card ≤ 27 := by
    have := face_le iso p
    have r := face_budget d
    have k := card_le_univ g.v
    rw [Fintype.card_fin] at k
    omega
  by_contra fail
  have none : ∀ L ∈ B13Forest.finals, ¬ embeds h (cycle 21 13) L.toFinset :=
    fun L m e => fail ⟨L,m,continuous_of_embeds small map seq a lap e⟩
  have hlib : B13.library.entries = B13.allEntries13 := rfl
  have done' : Refuted (RimForest.test B13.library 27 B13Forest.finals) [] := by
    unfold RimForest.test; rw [hlib]; exact done
  apply done' _ (RimForest.rules B13.library 27 B13Forest.finals (by decide)
    d iso bd bound seq map (small.trans_le le) a lap (mark _ (Subset.refl _)) surf p none) rfl
  exact ⟨counted_nil,Equiv.refl _,fun _ _ => ⟨rfl,rfl⟩,by simp⟩

end Cover21

namespace Cover21
open DiskCover DiskCover.Plantri DiskCover.TwentyOne

def wheel13 : List (Face 21) := B13Forest.finals.headD []

theorem singleton13 : B13Forest.finals = [wheel13] := by rfl

theorem necessary13 {t : ℝ} (le : t ≤ limit) (imp : Improvement 21 t) :
    ContinuousCase 13 wheel13 t := by
  obtain ⟨L,m,p⟩ := reach13 le imp B13Forest.checked
  rw [singleton13,List.mem_singleton] at m
  exact m ▸ p

end Cover21

namespace Cover21
open DiskCover DiskCover.Plantri DiskCover.Plantri.FixedRim DiskCover.TwentyOne
open DiskCover.FaceProjection Real

def triples {n} (L : List (Face n)) : Pattern :=
  L.reverse.map fun x => [x.1.val,x.2.1.val,x.2.2.val]

theorem cases_meet {n B : ℕ} [NeZero n] {L : List (Face n)} {t : ℝ}
    (p : ContinuousCase B L t) :
    ∃ (z : Layout n) (s : ℝ) (u : ℕ → Fin n) (θ : ℕ → ℝ),
      s < t ∧ (∀ i<n, (u i).val=i) ∧ Arcs z s B u θ ∧ θ B=θ 0+2*π ∧
      Meets z u s (triples L) := by
  obtain ⟨z,s,v,θ,lt,seq,a,lap,m⟩ := p
  let u := fun i => (⟨i%n,Nat.mod_lt _ (NeZero.pos _)⟩ : Fin n)
  have id (i : Fin n) : u i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  refine ⟨z,s,u,θ,lt,fun _ h => Nat.mod_eq_of_lt h,?_,lap,?_⟩
  · intro i hi
    have e := id (v i)
    rw [seq i hi] at e
    rw [e]
    exact a i hi
  intro f hf
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp hf
  obtain ⟨q,h,j,k⟩ := m _ (List.mem_reverse.mp mx)
  refine ⟨q,?_⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl <;> rw [id] <;> assumption

theorem sameFaces : triples (B13Forest.finals.headD []) = Tight13.faces := by rfl

end Cover21
