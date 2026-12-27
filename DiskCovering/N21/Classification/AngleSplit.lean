import DiskCovering.N21.Classification.FaceProjection
namespace DiskCover.FaceProjection
open Plantri TwentyOne AngleDag LocalProjection Real
inductive Tree where
  | leaf (t : Trace) (rs : List Row)
  | fork (e : Bound) (left right : Tree)

def opposite (e : Bound) : Bound := ⟨e.dst,e.src,-e.cost⟩

theorem cover_sides (θ : ℕ → ℝ) (e : Bound) : Holds θ e ∨ Holds θ (opposite e) := by
  simp only [Holds,Grid.B,opposite,Int.cast_neg]
  rcases le_total (θ e.dst-θ e.src) (e.cost*Grid.unit) with a|a
  · exact .inl a
  exact .inr (by linarith)

def treeOK (f : Pattern) (ctx : List Bound) : Tree → Bool
  | .leaf t rs =>
    (t.input.all fun e => primitive f e || memBounds e ctx) &&
    rs.all (site f) && needs t rs && checkUninflated 131423 500000 rs
  | .fork e l r => treeOK f (e::ctx) l && treeOK f (opposite e::ctx) r

theorem tree_reject {n} {z : Layout n} {u θ s} {f : Pattern} (lt : s < limit)
    (a : Arcs z s 14 u θ) (lap : θ 14=θ 0+2*π) (m : Meets z u s f)
    (tr : Tree) {ctx : List Bound} (h : treeOK f ctx tr)
    (valid : ∀ e ∈ ctx, Holds θ e) : False := by
  induction tr generalizing ctx with
  | leaf t rs =>
    simp only [treeOK,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,memBounds_iff] at h
    obtain ⟨⟨⟨pr,st⟩,paths⟩,ck⟩ := h
    obtain ⟨p,r⟩ := realize a lap m t.anchor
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

def treeBatch : List Pattern → List Tree → Bool
  | [],[] => true
  | f::fs,t::ts => treeOK f [] t && treeBatch fs ts
  | _,_ => false

theorem trees {fs : List Pattern} {ts : List Tree} (ok : treeBatch fs ts) :
    ∀ f ∈ fs, Excluded f := by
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

theorem treesExplicit (fs : List Pattern) (ts : List Tree) (ok : treeBatch fs ts = true) :
    ∀ f ∈ fs, Excluded f :=
  trees ok

open Lean in
elab "trees_kernel%" "(" fsS:term ")" "(" tsS:term ")" : term => do
  let listNatTy := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  let patTy := mkApp (mkConst ``List [.zero]) listNatTy
  let listPatTy := mkApp (mkConst ``List [.zero]) patTy
  let listTreeTy := mkApp (mkConst ``List [.zero]) (mkConst ``Tree)
  let fsE ← Elab.Term.elabTerm fsS (some listPatTy)
  let tsE ← Elab.Term.elabTerm tsS (some listTreeTy)
  let okProof := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkApp3 (mkConst ``treesExplicit) fsE tsE okProof

end DiskCover.FaceProjection
