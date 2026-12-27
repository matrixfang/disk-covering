import DiskCovering.N21.Classification.AngleDag
import DiskCovering.Optimization.LocalProjection
namespace DiskCover.ProjectionWords
open AngleDag LocalProjection ProofDag

def signed (x : ℕ) : ℤ := if x%2=0 then ↑(x/2) else -↑(x/2)-1
def bound (w : ℕ) : Bound := ⟨w%16,(w >>> 4)%16,signed (w >>> 8)⟩
def raw (ws : List ℕ) := ws.map bound
def node (w : ℕ) : Node Bound ℕ :=
  let b := bound (w >>> 12)
  if w%4096<64 then ⟨b,w%64,[]⟩ else ⟨b,0,[w%64,(w >>> 6)%64-1]⟩
def steps (ws : List ℕ) := ws.map node
def row (w : ℕ) : Row :=
  if w%2=0 then
    .rod ((w >>> 1)%64) ((w >>> 7)%64)
      (500000 * signed ((w >>> 13)%2097152)) (500000 * signed ((w >>> 34)%2097152))
      (↑(w >>> 55))
  else
    .arc ((w >>> 1)%16) (signed ((w >>> 5)%33554432)) (signed ((w >>> 30)%33554432))
      (500000 * signed ((w >>> 55)%4194304)) (500000 * signed ((w >>> 77)%4194304))
      (signed (w >>> 99))
def rows (ws : List ℕ) := ws.map row
end DiskCover.ProjectionWords

-- Produce data constructors only. No proof, Boolean result or equality is synthesized.
namespace DiskCover.ProjectionWords
open Lean Elab Term AngleDag LocalProjection ProofDag

private def rawIntLit (z : Int) : Expr :=
  if z ≥ 0 then
    mkApp (mkConst ``Int.ofNat) (mkRawNatLit z.toNat)
  else
    mkApp (mkConst ``Int.negSucc) (mkRawNatLit (-z - 1).toNat)

private def rawNatList (xs : List Nat) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (mkRawNatLit x) acc)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat))

def litBound (e : Bound) := mkApp3 (mkConst ``Bound.mk)
  (mkRawNatLit e.src) (mkRawNatLit e.dst) (rawIntLit e.cost)
def litRow : Row → Expr
  | .rod i j x y c => mkApp5 (mkConst ``Row.rod) (mkRawNatLit i) (mkRawNatLit j)
      (rawIntLit x) (rawIntLit y) (rawIntLit c)
  | .arc i l h x y g => mkApp6 (mkConst ``Row.arc) (mkRawNatLit i) (rawIntLit l)
      (rawIntLit h) (rawIntLit x) (rawIntLit y) (rawIntLit g)
def litNode (e : Node Bound ℕ) := mkApp5 (mkConst ``Node.mk)
  (mkConst ``Bound) (mkConst ``Nat) (litBound e.state) (mkRawNatLit e.cert) (rawNatList e.refs)

elab "packedRows[" ws:num,* "]" : term =>
  Meta.mkListLit (mkConst ``Row) (ws.getElems.toList.map fun w => litRow (row w.getNat))
elab "packedBounds[" ws:num,* "]" : term =>
  Meta.mkListLit (mkConst ``Bound) (ws.getElems.toList.map fun w => litBound (bound w.getNat))
elab "packedSteps[" ws:num,* "]" : term =>
  Meta.mkListLit (mkApp2 (mkConst ``Node) (mkConst ``Bound) (mkConst ``Nat))
    (ws.getElems.toList.map fun w => litNode (node w.getNat))
end DiskCover.ProjectionWords
