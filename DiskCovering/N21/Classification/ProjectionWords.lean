import DiskCovering.N21.Classification.AngleDag
import DiskCovering.N21.Classification.LocalProjection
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
#print axioms rows
#print axioms steps
end DiskCover.ProjectionWords

-- Produce data constructors only. No proof, Boolean result or equality is synthesized.
namespace DiskCover.ProjectionWords
open Lean Elab Term AngleDag LocalProjection ProofDag
def litBound (e : Bound) := mkApp3 (mkConst ``Bound.mk)
  (mkNatLit e.src) (mkNatLit e.dst) (mkIntLit e.cost)
def litRow : Row → Expr
  | .rod i j x y c => mkApp5 (mkConst ``Row.rod) (mkNatLit i) (mkNatLit j)
      (mkIntLit x) (mkIntLit y) (mkIntLit c)
  | .arc i l h x y g => mkApp6 (mkConst ``Row.arc) (mkNatLit i) (mkIntLit l)
      (mkIntLit h) (mkIntLit x) (mkIntLit y) (mkIntLit g)
def litNode (e : Node Bound ℕ) := mkApp5 (mkConst ``Node.mk)
  (mkConst ``Bound) (mkConst ``Nat) (litBound e.state) (mkNatLit e.cert) (toExpr e.refs)

elab "packedRows[" ws:num,* "]" : term =>
  Meta.mkListLit (mkConst ``Row) (ws.getElems.toList.map fun w => litRow (row w.getNat))
elab "packedBounds[" ws:num,* "]" : term =>
  Meta.mkListLit (mkConst ``Bound) (ws.getElems.toList.map fun w => litBound (bound w.getNat))
elab "packedSteps[" ws:num,* "]" : term =>
  Meta.mkListLit (mkApp2 (mkConst ``Node) (mkConst ``Bound) (mkConst ``Nat))
    (ws.getElems.toList.map fun w => litNode (node w.getNat))
end DiskCover.ProjectionWords
