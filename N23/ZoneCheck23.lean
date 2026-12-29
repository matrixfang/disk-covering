import Project23B15
namespace DiskCover.Zone23
open Project23B15
open Plantri Independent23 AngleDag LocalProjection Real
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
    (t.1.all fun e => primitive f e || decide (e ∈ ctx)) &&
    rs.all (site f) && pathCheck t.1 t.2.1 t.2.2 rs && check 124977 500000 rs
  | .fork e l r => treeOK f (e::ctx) l && treeOK f (opposite e::ctx) r

theorem tree_reject {n} {z : Layout n} {u θ s} {f : Pattern} (lt : s < (124977/500000:ℝ)^2)
    (a : Arcs z s 15 u θ) (lap : θ 15=θ 0+2*π) (m : Meets z u s f)
    (tr : Tree) {ctx : List Bound} (h : treeOK f ctx tr)
    (valid : ∀ e ∈ ctx, Holds θ e) : False := by
  induction tr generalizing ctx with
  | leaf t rs =>
    simp only [treeOK,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨pr,st⟩,paths⟩,ck⟩ := h
    obtain ⟨p,r⟩ := realize a lap m t.2.2
    apply reject_paths (s:=s) (θ:=θ) (p:=p) ck paths
    · intro e b
      rcases pr _ b with l|l
      · exact primitive_ok (lt.trans_le (by norm_num [cutoff])) a lap m _ l
      exact valid _ l
    · norm_num [cutoff] at lt ⊢; exact lt.le
    exact fun _ k => r _ (st _ k)
  | fork e left right il ir =>
    rw [treeOK,Bool.and_eq_true] at h
    rcases cover_sides θ e with k|k
    · exact il h.1 (List.forall_mem_cons.mpr ⟨k,valid⟩)
    exact ir h.2 (List.forall_mem_cons.mpr ⟨k,valid⟩)


open Project23B15 Plantri Independent23 AngleDag ProofDag Real
variable {n B N : ℕ} {z : Layout n} {u : ℕ → Fin n} {θ : ℕ → ℝ} {s : ℝ} {F : Pattern}

def Derived (B : ℕ) (F : Pattern) (ctx : List Bound) :=
  ∀ {n} {z : Layout n} {u θ s}, s < (124977/500000:ℝ)^2 → Arcs z s 15 u θ → θ 15=θ 0+2*π →
    Meets z u s F → ∀ e ∈ ctx, Holds θ e

theorem start : Derived 15 F [] := by intro n z u θ s lt a l m; simp

def cuts (B N : ℕ) (F : Pattern) (ctx : List Bound) : List (Bound × Tree) → Bool
  | [] => true
  | (e,t)::xs => treeOK F (opposite e::ctx) t && cuts 15 N F (e::ctx) xs

theorem advance {ctx : List Bound} (old : Derived 15 F ctx) {xs : List (Bound × Tree)}
    (ok : cuts 15 N F ctx xs) : Derived 15 F ((xs.map Prod.fst).reverse ++ ctx) := by
  induction xs generalizing ctx with
  | nil => simpa
  | cons x xs ih =>
    obtain ⟨e,t⟩ := x
    rw [cuts,Bool.and_eq_true] at ok
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ih ?_ ok.2
    intro n z u θ s lt a lap m
    have valid := old lt a lap m
    refine List.forall_mem_cons.mpr ⟨?_,valid⟩
    rcases cover_sides θ e with h|h
    · exact h
    exact (tree_reject lt a lap m t ok.1 (List.forall_mem_cons.mpr ⟨h,valid⟩)).elim

def finish (B : ℕ) (F : Pattern) (ctx input : List Bound)
    (ns : List (Node Bound ℕ)) (out : List Bound) :=
  (input.all fun e => primitive F e || decide (e ∈ ctx)) &&
  match execute (verify input) [] ns with
  | none => false
  | some db => out.all fun e => decide (e ∈ db)

theorem finish_ok {ctx input ns out} (old : Derived 15 F ctx)
    (ok : finish 15 F ctx input ns out) : Derived 15 F out := by
  intro n z u θ s lt a lap m
  unfold finish at ok
  rw [Bool.and_eq_true] at ok
  have valid : ∀ e ∈ input, Holds θ e := by
    intro e he
    have t := List.all_eq_true.mp ok.1 e he
    rw [Bool.or_eq_true,decide_eq_true_eq] at t
    exact t.elim (primitive_ok (lt.trans_le (by norm_num [cutoff])) a lap m e) (old lt a lap m e)
  cases e : execute (verify input) [] ns with
  | none => simp [e] at ok
  | some db =>
    simp only [e,List.all_eq_true,decide_eq_true_eq] at ok
    exact fun f h => bounds valid e f (ok.2 _ h)

#print axioms advance
#print axioms finish_ok
end DiskCover.Zone23
