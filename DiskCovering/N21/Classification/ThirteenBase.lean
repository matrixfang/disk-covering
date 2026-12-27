import DiskCovering.N21.Classification.Patterns13
import DiskCovering.N21.Classification.RimForest
import DiskCovering.N21.Classification.Piece
import Lean
open DiskCover DiskCover.Plantri DiskCover.Plantri.FixedRim DiskCover.Frontier DiskCover.ProofDag
open DiskCover.Compact
namespace B13Forest
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000

def finals : List (List (Face 21)) := [[(20, 18, 19), (20, 17, 18), (13, 20, 19), (16, 17, 20), (15, 16, 20), (14, 15, 20), (13, 14, 20), (18, 12, 19), (17, 10, 18), (16, 8, 17), (15, 6, 16), (14, 4, 15), (13, 2, 14), (0, 13, 19), (12, 0, 19), (11, 12, 18), (10, 11, 18), (9, 10, 17), (8, 9, 17), (7, 8, 16), (6, 7, 16), (5, 6, 15), (4, 5, 15), (3, 4, 14), (2, 3, 14), (1, 2, 13), (0, 1, 13)]]
noncomputable def verify := RimForest.testEntries 13 B13.allEntries13 27 finals
abbrev Closed := Refuted verify

noncomputable def bookTree13 : PTree FaceProjection.Pattern :=
  buildPatternTree% B13.allEntries13

noncomputable def fastVerify := quick13Entries 13 B13.allEntries13 bookTree13 27 finals

theorem fastVerify_eq : fastVerify = verify :=
  quick13Entries_eq 13 21 B13.allEntries13 bookTree13 27 finals rfl rfl

theorem certify13 (db : List (State 21)) (L : State 21) (ws : List (List ℕ))
    (p : survey mask13 13 fastVerify read13 db ws [start 13 L] = true)
    (good : ClosedDB verify db) : Closed L :=
  certifyRows fastVerify_eq ok13 (branchREntries 13 B13.allEntries13 27 finals)
    (spansREntries 13 B13.allEntries13 27 finals) read13 p good

open Lean in
elab_rules : term
  | `(certify13_kernel% ($dbS) ($lS) ($wsS) ($goodS)) => do
    let faceTy := mkApp (mkConst ``Face) (mkRawNatLit 21)
    let stateTy := mkApp (mkConst ``List [.zero]) faceTy
    let listStateTy := mkApp (mkConst ``List [.zero]) stateTy
    let actTy := mkApp2 (mkConst ``RimForest.Act) (mkRawNatLit 13) (mkRawNatLit 21)
    let listNatTy := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
    let wsTy := mkApp (mkConst ``List [.zero]) listNatTy
    let dbE ← Elab.Term.elabTerm dbS (some listStateTy)
    let lE ← Elab.Term.elabTerm lS (some stateTy)
    let wsE ← Elab.Term.elabTerm wsS (some wsTy)
    let goodTy := mkApp4 (mkConst ``ClosedDB) stateTy actTy (mkConst ``B13Forest.verify) dbE
    let goodE ← Elab.Term.elabTerm goodS (some goodTy)
    let pProof := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    return mkAppN (mkConst ``certify13) #[dbE, lE, wsE, pProof, goodE]

end B13Forest
