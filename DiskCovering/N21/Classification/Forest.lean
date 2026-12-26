import DiskCovering.N21.Classification.Subtree
import DiskCovering.N21.Classification.PackedRays
namespace DiskCover.ProofDag
variable {S C : Type} {check : S → C → List S → Bool}

def Refuted (check : S → C → List S → Bool) (s : S) :=
  ∀ (bad : S → Prop) (r : Rule S C bad), r.check=check → ¬ bad s

def ClosedDB (check : S → C → List S → Bool) (db : List S) :=
  ∀ x ∈ db, Refuted check x

theorem nilDB : ClosedDB check [] := by simp [ClosedDB]
theorem addDB {s : S} {db : List S} (x : Refuted check s) (xs : ClosedDB check db) :
    ClosedDB check (s::db) := List.forall_mem_cons.mpr ⟨x,xs⟩

def audit [BEq S] (check : S → C → List S → Bool) (db : List S)
    (ns : List (Node S C)) (s : S) :=
  (execute check db ns).isSome && (ns.reverse.head?.map Node.state == some s)

theorem stitch [BEq S] [LawfulBEq S] {db : List S} {ns : List (Node S C)} {s : S}
    (h : audit check db ns s) (good : ClosedDB check db) : Refuted check s := by
  intro bad r e
  simp only [audit,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨done,t⟩ := h
  rw [← e] at done
  obtain ⟨x,m,rfl⟩ := Option.map_eq_some_iff.mp t
  have u := List.mem_of_mem_head? (show x ∈ ns.reverse.head? from m)
  exact subtree r (fun y l => good y l bad r e) done x (List.mem_reverse.mp u)

#print axioms stitch
end DiskCover.ProofDag
namespace DiskCover.Frontier
open Finset Plantri Plantri.FixedRim TwentyOne Real ProofDag FaceProjection
variable {n : ℕ} {g h : Mesh n} {τ : Equiv.Perm (Fin n)}
variable {u : ℕ → Fin n} {θ : ℕ → ℝ} {z : Layout n} {s : ℝ}

set_option maxHeartbeats 1200000 in
theorem forest_no_rim14 {g : Mesh 21} (d : Disk g) (w : FeasibleBelow limit g)
    (size : g.b.card=14) (book : FaceProjection.Book)
    (done : Refuted (testAction (cycle 21 14) book 26) []) : False := by
  obtain ⟨h,m,σ,u,θ,y,r,iso,seq,small,f,arcs,lap,mark⟩ :=
    generate_best d w span (by omega) (by omega)
  unfold layer at m
  have surf := liftSurface d iso m
  have map := transfer iso f
  obtain ⟨bd,p⟩ := facts m
  rw [size] at bd p seq arcs lap mark
  have a : Arcs (y ∘ σ.symm) r 14 (σ ∘ u) θ := by
    simpa [Arcs] using arcs
  have aligned := align14 (u:=σ ∘ u) seq
  have bound : h.f.card ≤ 26 := by
    have t := face_le iso p
    have r := face_budget d
    have k := card_le_univ g.v
    rw [Fintype.card_fin] at k
    omega
  obtain ⟨v,hv⟩ := witness_origin d f
  apply done _ (fastRules book 26 d iso bd bound aligned map small a lap
    (simple_ok surf p aligned) ⟨σ v,by simpa using hv⟩ (mark _ (Subset.refl _)) surf) rfl
  exact ⟨counted_nil,Equiv.refl _,fun _ _ => ⟨rfl,rfl⟩,by simp⟩

#print axioms forest_no_rim14
end DiskCover.Frontier
