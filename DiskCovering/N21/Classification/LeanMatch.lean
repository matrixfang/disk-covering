import DiskCovering.N21.Lower.Frame
namespace DiskCover.Compact
open Frontier Plantri Plantri.FixedRim FaceProjection ProofDag
variable {n B : ℕ}

def containsPattern (L : State n) (v : ℕ → Fin n) (f : Pattern) :=
  f.all fun a => L.any fun x => a.all fun i =>
    v i == x.1 || v i == x.2.1 || v i == x.2.2

theorem contains_eq (L : State n) (v : ℕ → Fin n) (f : Pattern) :
    containsPattern L v f = Matches L.toFinset v f := by
  apply Bool.eq_iff_iff.mpr
  simp [containsPattern,Matches,List.all_eq_true,List.any_eq_true,or_assoc]

def quick14 (r : List (Pair n)) (book : Book) (fuel : ℕ)
    (L : State n) (c : Action n) (ys : List (State n)) :=
  match c with
  | .motif h =>
    if k : 14 ≤ n then
      match book.entries[h.id]? with
      | none => false
      | some f => containsPattern L (naming k h.shift h.rev h.inner) f
    else false
  | a => testAction r book fuel L a ys

theorem quick14_eq (r : List (Pair n)) (book : Book) (fuel : ℕ) :
    quick14 r book fuel = testAction r book fuel := by
  funext L c ys
  cases c <;> try rfl
  simp only [quick14,testAction,checkHit]
  split <;> first | rfl | (split <;> simp_all [contains_eq])

def quick13 (book : RimProjection.Book B) (fuel : ℕ) (endpoints : List (State n))
    (L : State n) (c : RimForest.Act B n) (ys : List (State n)) :=
  match c with
  | .motif h =>
    if k : B ≤ n then
      match book.entries[h.id]? with
      | none => false
      | some f => containsPattern L (RimProjection.naming k h) f
    else false
  | a => RimForest.test book fuel endpoints L a ys

theorem quick13_eq (book : RimProjection.Book B) (fuel : ℕ) (endpoints : List (State n)) :
    quick13 book fuel endpoints = RimForest.test book fuel endpoints := by
  funext L c ys
  cases c <;> try rfl
  simp only [quick13,RimForest.test,RimProjection.hit]
  split <;> first | rfl | (split <;> simp_all [contains_eq])

theorem faster {C : Type} {t : Tables} {check alt : State n → C → List (State n) → Bool}
    (eq : alt = check) (h : checked n B t) (d : BranchLaw B check) (s : SpanLaw B check)
    (read : ℕ → Cmd n C) {db : List (State n)} {L ws}
    (ok : walk t B alt read db ws [start B L]) (good : ClosedDB check db) :
    Refuted check L := by
  subst alt
  exact cached h d s read ok good
#print axioms faster
end DiskCover.Compact
