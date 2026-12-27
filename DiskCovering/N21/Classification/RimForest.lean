import DiskCovering.N21.Classification.FastDag
import DiskCovering.N21.Classification.RimBranch
import DiskCovering.N21.Classification.Origin21

namespace DiskCover.ProofDag
variable {S C : Type} {Bad : S → Prop}

theorem subtree (r : Rule S C Bad) {db : List S} {ns : List (Node S C)}
    (good : ∀ x ∈ db, ¬ Bad x)
    (h : (run r db ns).isSome = true) (t : Node S C) (mt : t ∈ ns) :
    ¬ Bad t.state := by
  induction ns generalizing db with
  | nil => simp at mt
  | cons n ns ih =>
    rw [run,execute] at h
    cases e : fetch db n.refs with
    | none => simp [e] at h
    | some xs =>
      by_cases k : r.check n.state n.cert xs = true
      · simp [e,k] at h
        have z : ¬ Bad n.state := by
          intro b
          obtain ⟨y,m,v⟩ := r.sound _ _ _ k b
          exact fetch_ok good e _ m v
        rcases List.mem_cons.mp mt with rfl|m
        · exact z
        exact ih (List.forall_mem_cons.mpr ⟨z,good⟩) h m
      · simp [e,k] at h

end DiskCover.ProofDag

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

end DiskCover.Frontier

namespace DiskCover.Rim12
open Plantri Plantri.FixedRim TwentyOne Frontier Real ProofDag
variable {n B : ℕ} {g : Mesh n} {L : List (Face n)} {z : Layout n} {s : ℝ}
variable {u : ℕ → Fin n} {θ : ℕ → ℝ} {i j v : Fin n}

def wide (B : ℕ) (L : List (Face n)) (i j v : Fin n) (a b : ℕ) :=
  decide (i.val < j.val ∧ j.val < B ∧ B < min (j.val-i.val) (B-(j.val-i.val))+10) &&
    linkAt L a i v && linkAt L b v j

theorem wide_ok {a b} (size : B ≤ 15) (seq : ∀ i<B, (u i).val=i)
    (w : Witness g z s) (lt : s < limit)
    (arcs : Arcs z s B u θ) (lap : θ B=θ 0+2*π) (h : wide B L i j v a b) :
    ¬ embeds g (cycle n B) L.toFinset := by
  rintro ⟨σ,rim,ok⟩
  simp only [wide,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ij,jl,d⟩,x⟩,y⟩ := h
  have p := edge_at ok x
  have q := edge_at ok y
  have fix (i : Fin n) (hi : i.val<B) : σ i=u i.val :=
    (fixesCycle σ rim i hi).trans (Fin.ext (seq _ hi).symm)
  rw [fix _ (ij.trans jl)] at p
  rw [fix _ jl] at q
  exact d.not_ge (shared lt w arcs lap ij jl p q size)

def allNear (L : List (Face n)) (xs : List (Fin n × ℕ)) :=
  (List.finRange n).all fun v => if v.val<12 then true else
    match xs[v.val-12]? with
    | none => false
    | some (i,a) => decide (i.val<12) && linkAt L a i v

theorem near_ok {xs} (seq : ∀ i<12, (u i).val=i)
    (w : Witness g z s) (lt : s < limit) (arcs : Arcs z s 12 u θ) (lap : θ 12=θ 0+2*π)
    (origin : ∃ x, d (0,0) (z x) ≤ s) (test : allNear L xs) :
    ¬ embeds g (cycle n 12) L.toFinset := by
  rintro ⟨σ,rim,ok⟩
  obtain ⟨x,c⟩ := origin
  obtain ⟨v,rfl⟩ := σ.surjective x
  have fix (i : Fin n) (hi : i.val<12) : σ i=u i.val :=
    (fixesCycle σ rim i hi).trans (Fin.ext (seq _ hi).symm)
  by_cases low : v.val<12
  · obtain ⟨ord,p⟩ := arcs v.val low
    have m := p _ ⟨le_rfl,ord⟩
    rw [← fix _ low] at m
    have q := diameter_sq m c
    have t := onCircle (θ v.val)
    simp only [d,sub_zero] at q
    unfold sq at t
    unfold limit at lt
    linarith
  have t := List.all_eq_true.mp test v (by simp)
  simp only [low,ite_false] at t
  split at t
  · contradiction
  simp only [Bool.and_eq_true,decide_eq_true_eq] at t
  have p := edge_at ok t.2
  rw [fix _ t.1] at p
  exact origin_far w lt arcs lap c t.1 p

inductive Act (n : ℕ) where
  | split (i j : Fin n) (m : ℕ) (ks : List (Fin n))
  | span (i j v : Fin n) (a b : ℕ)
  | order (ts : List (Claim n)) (a : ℕ)
  | center (xs : List (Fin n × ℕ))
  | motif (hit : RimProjection.Match 12 n)

def test (book : RimProjection.Book 12) (L : List (Face n)) (c : Act n)
    (ys : List (List (Face n))) :=
  match c with
  | .split i j m ks => domain 12 L i j m ks && (ys == ks.map fun k => (i,j,k)::L)
  | .span i j v a b => wide 12 L i j v a b
  | .order ts a => orderCut 12 L ts a
  | .center xs => allNear L xs
  | .motif hit => RimProjection.hit book L.toFinset hit

def rules12 (book : RimProjection.Book 12) (rim : g.b=(cycle n 12).toFinset)
    (seq : ∀ i<12, (u i).val=i) (w : Witness g z s) (lt : s < limit)
    (arcs : Arcs z s 12 u θ) (lap : θ 12=θ 0+2*π)
    (origin : ∃ v, d (0,0) (z v) ≤ s) (mark : first 12 g.f)
    (surf : Surface g) (poolOK : g.f ⊆ pool (permitted n 12 9)) :
    Rule (List (Face n)) (Act n) (fun L => embeds g (cycle n 12) L.toFinset) where
  check := test book
  sound := by
    intro L c ys p emb
    cases c with
    | split i j m ks =>
      simp only [test,Bool.and_eq_true,beq_iff_eq] at p
      obtain ⟨k,t,a⟩ := domain_ok surf rim poolOK p.1 emb
      rw [p.2]
      exact ⟨_,List.mem_map.mpr ⟨k,t,rfl⟩,a⟩
    | span i j v a b =>
      exact (wide_ok (i:=i) (j:=j) (v:=v) (a:=a) (b:=b) (by decide) seq w lt arcs lap p emb).elim
    | order ts a =>
      exact (order_ok (ts:=ts) (a:=a) surf mark fixesCycle p emb).elim
    | center xs => exact (near_ok (xs:=xs) seq w lt arcs lap origin p emb).elim
    | motif hit => exact (RimProjection.hit_ok book hit w lt arcs lap seq fixesCycle p emb).elim

theorem noRim {g : Mesh 21} (disk : Disk g) (better : FeasibleBelow limit g)
    (size : g.b.card=12) (book : RimProjection.Book 12)
    (done : Refuted (test (n:=21) book) []) : False := by
  obtain ⟨h,m,σ,u,θ,y,r,iso,seq,small,f,arcs,lap,mark⟩ :=
    generate_best disk better span (by omega) (by omega)
  unfold layer at m
  have surf := liftSurface disk iso m
  obtain ⟨bd,p⟩ := facts m
  rw [size] at bd p seq arcs lap mark
  have a : Arcs (y ∘ σ.symm) r 12 (σ ∘ u) θ := by simpa [Arcs] using arcs
  obtain ⟨v,hv⟩ := witness_origin disk f
  apply done _ (rules12 book bd seq (transfer iso f) small a lap
    ⟨σ v,by simpa using hv⟩ (mark _ (Finset.Subset.refl _)) surf p) rfl
  exact ⟨Equiv.refl _,fun _ _ => ⟨rfl,rfl⟩,by simp⟩

end DiskCover.Rim12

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

def testEntries (B : ℕ) (entries : List FaceProjection.Pattern) (fuel : ℕ)
    (finals : List (List (Face n)))
    (L : List (Face n)) (c : Act B n) (ys : List (List (Face n))) :=
  match c with
  | .split i j m ks => domain B L i j m ks && (ks.all fun k => decide (j ≠ k ∧ k ≠ i)) && (ys == ks.map fun k => (i,j,k)::L)
  | .span i j v a b => Rim12.wide B L i j v a b
  | .cross i j k l x y a b c d => crosses B L i j k l x y a b c d
  | .order ts a => orderCut B L ts a
  | .budget jobs => exhausted (cycle n B) L fuel jobs
  | .motif hit => RimProjection.hitEntries B entries L.toFinset hit
  | .keep => finals.contains L

abbrev test (book : RimProjection.Book B) (fuel : ℕ) (finals : List (List (Face n))) :=
  testEntries B book.entries fuel finals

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
      simp only [test,testEntries,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at p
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

end DiskCover.RimForest
