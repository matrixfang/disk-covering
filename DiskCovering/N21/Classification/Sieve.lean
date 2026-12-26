import DiskCovering.N21.Classification.Principles
import DiskCovering.N21.Classification.LeanMatch
namespace DiskCover.Compact
open Plantri ProofDag
variable {n B : ℕ} {C : Type} {t : Tables}
variable {check : State n → C → List (State n) → Bool} {read : ℕ → Cmd n C}

-- A row is the entire domain, in canonical order. Zero requests recursion.
def excludes (check : State n → C → List (State n) → Bool) (read : ℕ → Cmd n C)
    (L : State n) (w : ℕ) : Bool :=
  match read w with
  | .leaf c => check L c []
  | _ => false

theorem excludes_ok {L : State n} {w : ℕ} (p : excludes check read L w) :
    Refuted check L := by
  intro bad r e b
  unfold excludes at p
  split at p
  · rw [← e] at p
    simpa using r.sound _ _ _ p b
  contradiction

def verifyRow (check : State n → C → List (State n) → Bool) (read : ℕ → Cmd n C)
    (L : State n) (i j : Fin n) : List (Fin n) → List ℕ → Bool
  | [], [] => true
  | k::ks,w::ws => (w == 0 || excludes check read ((i,j,k)::L) w) &&
      verifyRow check read L i j ks ws
  | _,_ => false

def childrenOf (f : Frame n B) (i j : Fin n) (xs : List (Frame n B)) :
    List (Fin n) → List ℕ → List (Frame n B)
  | k::ks,w::ws =>
      let tail := childrenOf f i j xs ks ws
      if w == 0 then add f i j k :: tail else tail
  | _,_ => xs

theorem row_ok (f : Frame n B) (i j : Fin n) (xs : List (Frame n B))
    (ks : List (Fin n)) (ws : List ℕ) (p : verifyRow check read f.faces i j ks ws)
    (q : ClosedDB check ((childrenOf f i j xs ks ws).map Frame.faces)) :
    ClosedDB check (xs.map Frame.faces) ∧ ∀ k ∈ ks, Refuted check ((i,j,k)::f.faces) := by
  induction ks generalizing ws with
  | nil => cases ws <;> exact ⟨q,by simp⟩
  | cons k ks ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [verifyRow,Bool.and_eq_true] at p
      rw [childrenOf] at q
      have h : Refuted check ((i,j,k)::f.faces) ∧
          ClosedDB check ((childrenOf f i j xs ks ws).map Frame.faces) := by
        by_cases z : (w == 0) = true
        · rw [ite_eq_left z,List.map_cons] at q
          exact List.forall_mem_cons.mp q
        rw [ite_eq_right z] at q
        exact ⟨excludes_ok (((Bool.or_eq_true _ _).mp p.1).resolve_left z),q⟩
      obtain ⟨a,b⟩ := ih ws p.2 h.2
      exact ⟨a,List.forall_mem_cons.mpr ⟨h.1,b⟩⟩

def survey (t : Tables) (B : ℕ) (check : State n → C → List (State n) → Bool)
    (read : ℕ → Cmd n C) (db : List (State n)) :
    List (List ℕ) → List (Frame n B) → Bool
  | [], xs => xs.isEmpty
  | (w::row)::ws,f::xs =>
    match read w with
    | .fork i j =>
      let ks := available t f.cache i j
      demandAt f i j && verifyRow check read f.faces i j ks row &&
        survey t B check read db ws (childrenOf f i j xs ks row)
    | .use a => row.isEmpty && (db[a]? == some f.faces) && survey t B check read db ws xs
    | .leaf c => row.isEmpty && check f.faces c [] && survey t B check read db ws xs
  | _,_ => false

theorem completeRows (ok : checked n B t) (d : BranchLaw B check) (s : SpanLaw B check)
    {db : List (State n)} {ws} {xs : List (Frame n B)}
    (p : survey t B check read db ws xs) (good : ClosedDB check db) :
    ClosedDB check (xs.map Frame.faces) := by
  induction ws generalizing xs with
  | nil => cases xs with
           | nil => exact nilDB
           | cons => contradiction
  | cons u ws ih =>
    cases xs with
    | nil => exact nilDB
    | cons f xs =>
      cases u with
      | nil => contradiction
      | cons w row =>
        rw [survey] at p
        split at p <;> simp only [Bool.and_eq_true] at p
        · rename_i i j _
          obtain ⟨a,c⟩ := row_ok f i j xs _ row p.1.2 (ih p.2)
          apply addDB _ a
          intro bad r e b
          have pend : pendingAt B f.faces i j := by
            simpa only [demandAt,f.valid,(index_ok B f.faces).1,pendingAt] using p.1.1
          obtain ⟨k,m,h⟩ := batch d s r e pend b
          rw [f.valid] at c
          rw [← combined_eq ok] at m
          exact c k m bad r e h
        · exact addDB (good _ (List.mem_of_getElem? (beq_iff_eq.mp p.1.2))) (ih p.2)
        · apply addDB _ (ih p.2)
          intro bad r e b
          have q := p.1.2
          rw [← e] at q
          simpa using r.sound _ _ _ q b

theorem certifyRows {alt : State n → C → List (State n) → Bool}
    (eq : alt = check) (ok : checked n B t) (d : BranchLaw B check) (s : SpanLaw B check)
    (decoder : ℕ → Cmd n C) {db : List (State n)} {L ws}
    (p : survey t B alt decoder db ws [start B L]) (good : ClosedDB check db) :
    Refuted check L := by
  subst alt
  exact completeRows ok d s p good _ (by simp [start])
#print axioms certifyRows
end DiskCover.Compact
