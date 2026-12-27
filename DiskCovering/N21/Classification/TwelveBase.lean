import DiskCovering.N21.Classification.RimForest
import DiskCovering.N21.Classification.Tables.Rim12Geo0
import DiskCovering.N21.Classification.Piece
import Lean
open DiskCover DiskCover.Plantri DiskCover.Plantri.FixedRim DiskCover.Frontier DiskCover.ProofDag
open DiskCover.Compact
namespace B12Forest
set_option maxHeartbeats 24000000
set_option maxRecDepth 16000

def library : RimProjection.Book 12 :=
  ⟨FaceProjection.Rim12Geo0.fs,FaceProjection.Rim12Geo0.excluded⟩
def verify := Rim12.test (n:=21) library
abbrev Closed := Refuted verify

noncomputable def bookTree12 : PTree FaceProjection.Pattern :=
  buildPatternTree% library.entries

noncomputable def fastVerify := quick12Tree (n := 21) library bookTree12

theorem fastVerify_eq : fastVerify = verify :=
  quick12Tree_eq 21 library bookTree12 rfl rfl

theorem stitch12 (db : List (List (Face 21)))
    (ns : List (Node (List (Face 21)) (Rim12.Act 21))) (s : List (Face 21))
    (h : audit fastVerify db ns s = true) (good : ClosedDB verify db) : Closed s := by
  have h' : audit verify db ns s = true := by simpa only [fastVerify_eq] using h
  exact stitch h' good

open Lean in
elab "stitch12_kernel%" "(" dbS:term ")" "(" nsS:term ")" "(" sS:term ")" "(" goodS:term ")" : term => do
  let faceTy := mkApp (mkConst ``Face) (mkRawNatLit 21)
  let stateTy := mkApp (mkConst ``List [.zero]) faceTy
  let listStateTy := mkApp (mkConst ``List [.zero]) stateTy
  let actTy := mkApp (mkConst ``Rim12.Act) (mkRawNatLit 21)
  let nodeTy := mkApp2 (mkConst ``Node) stateTy actTy
  let listNodeTy := mkApp (mkConst ``List [.zero]) nodeTy
  let dbE ← Elab.Term.elabTerm dbS (some listStateTy)
  let nsE ← Elab.Term.elabTerm nsS (some listNodeTy)
  let sE ← Elab.Term.elabTerm sS (some stateTy)
  let goodTy := mkApp4 (mkConst ``ClosedDB) stateTy actTy (mkConst ``B12Forest.verify) dbE
  let goodE ← Elab.Term.elabTerm goodS (some goodTy)
  let hProof := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return mkAppN (mkConst ``stitch12) #[dbE, nsE, sE, hProof, goodE]

end B12Forest
