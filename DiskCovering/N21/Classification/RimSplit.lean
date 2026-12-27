import DiskCovering.N21.Classification.AngleSplit
import DiskCovering.N21.Classification.RimProjection

namespace DiskCover.RimProjection
open Plantri TwentyOne AngleDag LocalProjection Real FaceProjection
variable {B N : ℕ}

def treeOK (B N : ℕ) (f : Pattern) (ctx : List Bound) : Tree → Bool
  | .leaf t rs =>
    (t.input.all fun e => primitive B f e || memBounds e ctx) &&
    rs.all (site B N f) && needs t rs && checkUninflated 131423 500000 rs
  | .fork e l r => treeOK B N f (e::ctx) l && treeOK B N f (opposite e::ctx) r

theorem tree_reject {n} {z : Layout n} {u θ s} {f : Pattern} (lt : s < limit)
    (a : Arcs z s B u θ) (lap : θ B=θ 0+2*π) (m : Meets z u s f)
    (tr : Tree) {ctx : List Bound} (h : treeOK B N f ctx tr)
    (valid : ∀ e ∈ ctx, Holds θ e) : False := by
  induction tr generalizing ctx with
  | leaf t rs =>
    simp only [treeOK,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,memBounds_iff] at h
    obtain ⟨⟨⟨pr,st⟩,paths⟩,ck⟩ := h
    obtain ⟨p,r⟩ := realize (N:=N) a lap m t.anchor
    apply reject_trail_uninflated (s:=s) (θ:=θ) (p:=p) ck paths
    · intro e b
      rcases pr _ b with l|l
      · exact primitive_ok lt a lap m _ l
      exact valid _ l
    · norm_num [limit] at lt ⊢; exact lt.le
    exact fun _ k => r _ (st _ k)
  | fork e left right il ir =>
    rw [treeOK,Bool.and_eq_true] at h
    rcases cover_sides θ e with k|k
    · exact il h.1 (List.forall_mem_cons.mpr ⟨k,valid⟩)
    exact ir h.2 (List.forall_mem_cons.mpr ⟨k,valid⟩)

def treeBatch (B N : ℕ) : List Pattern → List Tree → Bool
  | [],[] => true
  | f::fs,t::ts => treeOK B N f [] t && treeBatch B N fs ts
  | _,_ => false

theorem trees {fs : List Pattern} {ts : List Tree} (ok : treeBatch B N fs ts) :
    ∀ f ∈ fs, Excluded B f := by
  induction fs generalizing ts with
  | nil => simp
  | cons f fs ih =>
    cases ts with
    | nil => simp [treeBatch] at ok
    | cons t ts =>
      rw [treeBatch,Bool.and_eq_true] at ok
      refine List.forall_mem_cons.mpr ⟨?_,ih ok.2⟩
      intro n z u θ s lt a lap m
      exact tree_reject lt a lap m t ok.1 (by simp)

theorem treesExplicit (B N : ℕ) (fs : List Pattern) (ts : List Tree)
    (ok : treeBatch B N fs ts = true) : ∀ f ∈ fs, Excluded B f :=
  trees ok

open Lean in
elab "rimTrees_kernel%" "(" bS:term ")" "(" nS:term ")"
    "(" fsS:term ")" "(" tsS:term ")" : term => do
  let listNatTy := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  let patTy := mkApp (mkConst ``List [.zero]) listNatTy
  let listPatTy := mkApp (mkConst ``List [.zero]) patTy
  let listTreeTy := mkApp (mkConst ``List [.zero]) (mkConst ``FaceProjection.Tree)
  let bE ← Elab.Term.elabTerm bS (some (mkConst ``Nat))
  let nE ← Elab.Term.elabTerm nS (some (mkConst ``Nat))
  let fsE ← Elab.Term.elabTerm fsS (some listPatTy)
  let tsE ← Elab.Term.elabTerm tsS (some listTreeTy)
  let okProof := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkAppN (mkConst ``treesExplicit) #[bE, nE, fsE, tsE, okProof]

end DiskCover.RimProjection
