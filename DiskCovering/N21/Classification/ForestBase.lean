import DiskCovering.N21.Classification.Patterns14
import DiskCovering.N21.Classification.RimForest
import DiskCovering.N21.Classification.Piece
import Lean
open DiskCover DiskCover.Plantri DiskCover.Plantri.FixedRim DiskCover.Frontier DiskCover.ProofDag
open DiskCover.Compact
namespace B14Forest
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000

noncomputable def verify := testEntries (cycle 21 14) Cover21.allEntries14 26
abbrev Closed := Refuted verify

noncomputable def bookTree14 : PTree FaceProjection.Pattern :=
  buildPatternTree% Cover21.allEntries14

noncomputable def fastVerify := quick14Entries (cycle 21 14) Cover21.allEntries14 bookTree14 26

theorem fastVerify_eq : fastVerify = verify :=
  quick14Entries_eq (cycle 21 14) Cover21.allEntries14 bookTree14 26 rfl rfl

theorem certify14 (db : List (State 21)) (L : State 21) (ws : List (List ℕ))
    (p : survey mask14 14 fastVerify read14 db ws [start 14 L] = true)
    (good : ClosedDB verify db) : Closed L :=
  certifyRows fastVerify_eq ok14 (branch14Entries Cover21.allEntries14 26)
    (spans14Entries Cover21.allEntries14 26) read14 p good

open Lean in
elab_rules : term
  | `(certify14_kernel% ($dbS) ($lS) ($wsS) ($goodS)) => do
    let faceTy := mkApp (mkConst ``Face) (mkRawNatLit 21)
    let stateTy := mkApp (mkConst ``List [.zero]) faceTy
    let listStateTy := mkApp (mkConst ``List [.zero]) stateTy
    let actTy := mkApp (mkConst ``Frontier.Action) (mkRawNatLit 21)
    let listNatTy := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
    let wsTy := mkApp (mkConst ``List [.zero]) listNatTy
    let dbE ← Elab.Term.elabTerm dbS (some listStateTy)
    let lE ← Elab.Term.elabTerm lS (some stateTy)
    let wsE ← Elab.Term.elabTerm wsS (some wsTy)
    let goodTy := mkApp4 (mkConst ``ClosedDB) stateTy actTy (mkConst ``B14Forest.verify) dbE
    let goodE ← Elab.Term.elabTerm goodS (some goodTy)
    let pProof := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    return mkAppN (mkConst ``certify14) #[dbE, lE, wsE, pProof, goodE]

end B14Forest
