import DiskCovering.N21.Classification.Rim12
namespace DiskCover.RimForest
open Finset Plantri Plantri.FixedRim TwentyOne Frontier ProofDag Real
variable {n B : ℕ} {g h : Mesh n} {τ : Equiv.Perm (Fin n)}
variable {z : Layout n} {s : ℝ} {u : ℕ → Fin n} {θ : ℕ → ℝ}

inductive Act (B n : ℕ) where
  | split (i j : Fin n) (m : ℕ) (ks : List (Fin n))
  | budget (jobs : List (Pair n))
  | span (i j v : Fin n) (a b : ℕ)
  | cross (i j k l x y : Fin n) (a b c d : ℕ)
  | order (ts : List (Claim n)) (a : ℕ)
  | motif (hit : RimProjection.Match B n)
  | keep

def test (book : RimProjection.Book B) (fuel : ℕ) (finals : List (List (Face n)))
    (L : List (Face n)) (c : Act B n) (ys : List (List (Face n))) :=
  match c with
  | .split i j m ks => domain B L i j m ks && (ks.all fun k => decide (j ≠ k ∧ k ≠ i)) && (ys == ks.map fun k => (i,j,k)::L)
  | .span i j v a b => Rim12.wide B L i j v a b
  | .cross i j k l x y a b c d => crosses B L i j k l x y a b c d
  | .order ts a => orderCut B L ts a
  | .budget jobs => exhausted (cycle n B) L fuel jobs
  | .motif hit => RimProjection.hit book L.toFinset hit
  | .keep => finals.contains L

def rules (book : RimProjection.Book B) (fuel : ℕ) (finals : List (List (Face n)))
    (width : B ≤ 15) (disk : Disk g) (iso : Relabel g h τ)
    (rim : h.b=(cycle n B).toFinset) (size : h.f.card ≤ fuel)
    (seq : ∀ i<B, (u i).val=i) (w : Witness h z s) (lt : s < limit)
    (arcs : Arcs z s B u θ) (lap : θ B=θ 0+2*π)
    (mark : first B h.f) (surf : Surface h) (poolOK : h.f ⊆ pool (permitted n B 9))
    (none : ∀ L ∈ finals, ¬ embeds h (cycle n B) L.toFinset) :
    Rule (List (Face n)) (Act B n) (viable h (cycle n B)) where
  check := test book fuel finals
  sound := by
    intro L c ys p emb
    cases c with
    | split i j m ks =>
      simp only [test,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at p
      obtain ⟨k,t,a⟩ := domain_ok surf rim poolOK p.1.1 emb.2
      rw [p.2]
      refine ⟨_,List.mem_map.mpr ⟨k,t,rfl⟩,?_,a⟩
      have dem := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp p.1.1).1).1
      have dis : Disjoint (sides (i,j,k)) (L.toFinset.biUnion sides) := by
        rw [List.toFinset_cons] at a
        exact disjoint_left.mpr fun _ m => new_side dem (compatible_ok surf a) m
      have v := emb.1
      unfold Counted at *
      rw [List.toFinset_cons,biUnion_insert,card_union_of_disjoint dis,v,List.length_cons]
      obtain ⟨jk,ki⟩ := p.1.2 k t
      have eq : (sides (i,j,k)).card = 3 := by simp [sides,jk,ki,Ne.symm ki]
      omega
    | budget jobs => exact (exhausted_ok (jobs:=jobs) surf rim size emb.1 p emb.2).elim
    | span i j v a b =>
      exact (Rim12.wide_ok (i:=i) (j:=j) (v:=v) (a:=a) (b:=b) width seq w lt arcs lap p emb.2).elim
    | cross i j k l x y a b c d =>
      exact (crosses_ok (i:=i) (j:=j) (k:=k) (l:=l) (x:=x) (y:=y)
        (a:=a) (b:=b) (c:=c) (d:=d) disk iso rim p emb.2).elim
    | order ts a => exact (order_ok (ts:=ts) (a:=a) surf mark fixesCycle p emb.2).elim
    | motif hit => exact (RimProjection.hit_ok book hit w lt arcs lap seq fixesCycle p emb.2).elim
    | keep => exact (none L (List.contains_iff_mem.mp p) emb.2).elim

#print axioms rules
end DiskCover.RimForest
