import DiskCovering.N21.Classification.RimSplit
namespace DiskCover.RimProjection
open FaceProjection Plantri TwentyOne AngleDag ProofDag Real
variable {n B N : ℕ} {z : Layout n} {u : ℕ → Fin n} {θ : ℕ → ℝ} {s : ℝ} {F : Pattern}

def Derived (B : ℕ) (F : Pattern) (ctx : List Bound) :=
  ∀ {n} {z : Layout n} {u θ s}, s < limit → Arcs z s B u θ → θ B=θ 0+2*π →
    Meets z u s F → ∀ e ∈ ctx, Holds θ e

theorem start : Derived B F [] := by intro n z u θ s lt a l m; simp

def cuts (B N : ℕ) (F : Pattern) (ctx : List Bound) : List (Bound × Tree) → Bool
  | [] => true
  | (e,t)::xs => treeOK B N F (opposite e::ctx) t && cuts B N F (e::ctx) xs

theorem advance {ctx : List Bound} (old : Derived B F ctx) {xs : List (Bound × Tree)}
    (ok : cuts B N F ctx xs) : Derived B F ((xs.map Prod.fst).reverse ++ ctx) := by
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
  (input.all fun e => primitive B F e || decide (e ∈ ctx)) &&
  match execute (verify input) [] ns with
  | none => false
  | some db => out.all fun e => decide (e ∈ db)

theorem finish_ok {ctx input ns out} (old : Derived B F ctx)
    (ok : finish B F ctx input ns out) : Derived B F out := by
  intro n z u θ s lt a lap m
  unfold finish at ok
  rw [Bool.and_eq_true] at ok
  have valid : ∀ e ∈ input, Holds θ e := by
    intro e he
    have t := List.all_eq_true.mp ok.1 e he
    rw [Bool.or_eq_true,decide_eq_true_eq] at t
    exact t.elim (primitive_ok lt a lap m e) (old lt a lap m e)
  cases e : execute (verify input) [] ns with
  | none => simp [e] at ok
  | some db =>
    simp only [e,List.all_eq_true,decide_eq_true_eq] at ok
    exact fun f h => bounds valid e f (ok.2 _ h)

#print axioms advance
#print axioms finish_ok
end DiskCover.RimProjection
