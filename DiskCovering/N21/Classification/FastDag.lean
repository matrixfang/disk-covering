import DiskCovering.N21.Classification.FastCross
import DiskCovering.N21.Classification.FastLocal
import DiskCovering.N21.Classification.FastOrder
import DiskCovering.N21.Classification.OriginCycle
import DiskCovering.N21.Classification.SpanTable
namespace DiskCover.Frontier
open Finset Plantri Plantri.FixedRim TwentyOne Real ProofDag FaceProjection
variable {n : ℕ} {g h : Mesh n} {τ : Equiv.Perm (Fin n)}
variable {u : ℕ → Fin n} {θ : ℕ → ℝ} {z : Layout n} {s : ℝ}

inductive Action (n : ℕ) where
  | split (i j : Fin n) (m : ℕ) (ks : List (Fin n))
  | budget (jobs : List (Pair n))
  | span (i j v : Fin n) (a b : ℕ)
  | cross (i j k l x y : Fin n) (a b c d : ℕ)
  | radial (rs : Rays n)
  | order (ts : List (Claim n)) (a : ℕ)
  | localCut (cut : LocalCut n)
  | motif (hit : Hit n)

def testAction (R : List (Pair n)) (book : Book) (fuel : ℕ)
    (L : List (Face n)) (c : Action n) (ys : List (List (Face n))) :=
  match c with
  | .split i j m ks => splitCheck R L i j m ks && (ys == ks.map fun k => (i,j,k)::L)
  | .budget jobs => exhausted R L fuel jobs
  | .span i j v a b => far L i j v a b
  | .cross i j k l x y a b c d => crosses 14 L i j k l x y a b c d
  | .radial rs => blocked L rs
  | .order ts a => orderCut 14 L ts a
  | .localCut cut => localTest L cut
  | .motif hit => checkHit book L.toFinset hit

def fastRules (book : Book) (fuel : ℕ) (disk : Disk g) (iso : Relabel g h τ)
    (rim : h.b=(cycle n 14).toFinset) (size : h.f.card ≤ fuel)
    (seq : Aligned (cycle n 14) u) (w : Witness h z s) (lt : s < limit)
    (arcs : Arcs z s 14 u θ) (lap : θ 14=θ 0+2*π)
    (valid : ∀ A, embeds h (cycle n 14) A → simple A = true)
    (origin : ∃ v, DiskCover.d (0,0) (z v) ≤ s)
    (mark : first 14 h.f) (surf : Surface h) :
    Rule (List (Face n)) (Action n) (viable h (cycle n 14)) where
  check := testAction (cycle n 14) book fuel
  sound := by
    intro L c ys p emb
    cases c with
    | split i j m ks =>
      simp only [testAction,Bool.and_eq_true,beq_iff_eq] at p
      obtain ⟨k,t,a⟩ := split_ok surf rim valid p.1 emb
      rw [p.2]
      exact ⟨_,List.mem_map.mpr ⟨k,t,rfl⟩,a⟩
    | budget jobs => exact (exhausted_ok (jobs:=jobs) surf rim size emb.1 p emb.2).elim
    | span i j v a b =>
      exact (far_ok (i:=i) (j:=j) (v:=v) (a:=a) (b:=b) seq w lt arcs lap p emb.2).elim
    | cross i j k l x y a b c d =>
      exact (crosses_ok (i:=i) (j:=j) (k:=k) (l:=l) (x:=x) (y:=y)
        (a:=a) (b:=b) (c:=c) (d:=d) disk iso rim p emb.2).elim
    | radial rs => exact (blocked_ok (rs:=rs) seq w lt origin arcs lap p emb.2).elim
    | order ts a =>
      have fix (ρ : Equiv.Perm (Fin n))
          (rr : ∀ e ∈ cycle n 14, ρ e.1=e.1 ∧ ρ e.2=e.2)
          (v : Fin n) (hv : v.val < 14) : ρ v=v :=
        (fixed_owner seq rr hv).trans (Fin.ext (seq _ hv).1)
      exact (order_ok (ts:=ts) (a:=a) surf mark fix p emb.2).elim
    | localCut cut => exact (local_ok (cut:=cut) seq w lt arcs lap p emb.2).elim
    | motif hit => exact (checkHit_ok book hit w lt arcs lap seq p emb.2).elim

theorem fast_root (book : Book) (fuel : ℕ) (disk : Disk g) (iso : Relabel g h τ)
    (rim : h.b=(cycle n 14).toFinset) (size : h.f.card ≤ fuel)
    (seq : Aligned (cycle n 14) u) (w : Witness h z s) (lt : s < limit)
    (arcs : Arcs z s 14 u θ) (lap : θ 14=θ 0+2*π)
    (valid : ∀ A, embeds h (cycle n 14) A → simple A = true)
    (origin : ∃ v, DiskCover.d (0,0) (z v) ≤ s)
    (mark : first 14 h.f) (surf : Surface h) {ns : List (Node (List (Face n)) (Action n))} {xs}
    (done : execute (testAction (cycle n 14) book fuel) [] ns = some ([]::xs)) : False := by
  apply root (fastRules book fuel disk iso rim size seq w lt arcs lap valid origin mark surf) done
  exact ⟨counted_nil,Equiv.refl _,fun _ _ => ⟨rfl,rfl⟩,by simp⟩

set_option maxHeartbeats 1200000 in
theorem fast_no_rim14 {g : Mesh 21} (d : Disk g) (w : FeasibleBelow limit g)
    (size : g.b.card=14) (book : FaceProjection.Book)
    {ns : List (Node (List (Face 21)) (Action 21))} {xs}
    (done : execute (testAction (cycle 21 14) book 26) [] ns = some ([]::xs)) : False := by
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
  exact fast_root book 26 d iso bd bound aligned map small a lap (simple_ok surf p aligned) ⟨σ v,by simpa using hv⟩ (mark _ (Subset.refl _)) surf done

#print axioms fast_no_rim14
#print axioms fast_root
end DiskCover.Frontier
