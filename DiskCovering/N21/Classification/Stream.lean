import DiskCovering.N21.Classification.Batch

namespace DiskCover.Compact
open Plantri Plantri.FixedRim Frontier ProofDag
variable {n B : ℕ} {C : Type}

inductive Cmd (n : ℕ) (C : Type) where
  | fork (i j : Fin n)
  | use (idx : ℕ)
  | leaf (c : C)

def stack (B : ℕ) (L : State n) (i j : Fin n) (xs : List (State n)) :=
  (live B L i j).foldr (fun k rest => ((i,j,k)::L)::rest) xs

def run (B : ℕ) (check : State n → C → List (State n) → Bool)
    (read : ℕ → Cmd n C) (db : List (State n)) :
    List ℕ → List (State n) → Bool
  | [], xs => xs.isEmpty
  | _::_, [] => false
  | w::ws, L::xs =>
    match read w with
    | .fork i j => pendingAt B L i j && run B check read db ws (stack B L i j xs)
    | .use a => (db[a]? == some L) && run B check read db ws xs
    | .leaf a => check L a [] && run B check read db ws xs

theorem replay {check : State n → C → List (State n) → Bool}
    (d : BranchLaw B check) (s : SpanLaw B check)
    (read : ℕ → Cmd n C) {db xs : List (State n)} {ws}
    (ok : run B check read db ws xs) (good : ClosedDB check db) :
    ClosedDB check xs := by
  induction ws generalizing xs with
  | nil => simp [run] at ok; subst xs; exact nilDB
  | cons w ws ih =>
    cases xs with
    | nil => exact nilDB
    | cons L xs =>
      rw [run] at ok
      split at ok <;> obtain ⟨p,q⟩ := (Bool.and_eq_true _ _).mp ok <;> have a := ih q
      · rename_i i j e
        have t : stack B L i j xs =
            ((live B L i j).map fun k => (i,j,k)::L) ++ xs := by
          unfold stack
          induction live B L i j <;> simp_all only [List.foldr_nil,List.map_nil,List.nil_append,
            List.foldr_cons,List.map_cons,List.cons_append]
        rw [t] at a
        apply addDB _ (fun y h => a y (List.mem_append_right _ h))
        intro bad r eq b
        obtain ⟨k,m,v⟩ := batch d s r eq p b
        exact a _ (List.mem_append_left _ (List.mem_map.mpr ⟨k,m,rfl⟩)) bad r eq v
      · exact addDB (good _ (List.mem_of_getElem? (beq_iff_eq.mp p))) a
      apply addDB _ a
      intro bad r eq b
      rw [← eq] at p
      simpa using r.sound _ _ _ p b

theorem close {check : State n → C → List (State n) → Bool}
    (d : BranchLaw B check) (s : SpanLaw B check)
    (read : ℕ → Cmd n C) {db : List (State n)} {L ws}
    (ok : run B check read db ws [L]) (good : ClosedDB check db) :
    Refuted check L := replay d s read ok good _ (by simp)

theorem branch14 (book : FaceProjection.Book) (fuel : ℕ) :
    BranchLaw 14 (testAction (cycle n 14) book fuel) := by
  intro L i j p
  exact ⟨.split i j (next 14 L) (candidates 14 L i j),
    by simp only [testAction,Bool.and_eq_true,beq_iff_eq]; exact ⟨expand_all p,trivial⟩⟩

theorem spans14 (book : FaceProjection.Book) (fuel : ℕ) :
    SpanLaw 14 (testAction (cycle n 14) book fuel) := by
  intro L i j v a b h
  refine ⟨.span i j v a b,?_⟩
  simp only [testAction,far,Rim12.wide,Bool.and_eq_true,decide_eq_true_eq] at *
  exact ⟨⟨⟨h.1.1.1,h.1.1.2.1,by have := h.1.1.2.2; omega⟩,h.1.2⟩,h.2⟩

theorem branchR (book : RimProjection.Book B) (fuel : ℕ) (fin : List (State n)) :
    BranchLaw B (RimForest.test book fuel fin) := by
  intro L i j p
  exact ⟨.split i j (next B L) (candidates B L i j),
    Bool.and_eq_true _ _ |>.mpr ⟨domain_all p,beq_iff_eq.mpr rfl⟩⟩

theorem spansR (book : RimProjection.Book B) (fuel : ℕ) (fin : List (State n)) :
    SpanLaw B (RimForest.test book fuel fin) :=
  fun _ i j v a b h => ⟨.span i j v a b,h⟩
#print axioms close
end DiskCover.Compact
