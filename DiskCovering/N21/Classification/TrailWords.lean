import DiskCovering.N21.Classification.Trail
import DiskCovering.N21.Classification.ProjectionWords
import DiskCovering.N21.Classification.Digits
namespace DiskCover.ProjectionWords
open Lean Elab Term AngleDag LocalProjection ProofDag Digits

-- Internal nodes store two earlier indices. Reconstruct sums at elaboration,
-- then pass the entire ordinary program to the kernel certificate.
def buildProgram (s : String) : Program := Id.run do
  let data := numbers s
  let n := data[1]!
  let rawEdges := (data.extract 2 (2+n)).map bound
  let mut acc : List (Node Bound ℕ) := []
  let dummy : Bound := ⟨0,0,0⟩
  for w in data.extract (2+n) data.size do
    if w < 64 then
      acc := ⟨rawEdges[w]?.getD dummy,w,[]⟩ :: acc
    else
      let i := w%64
      let j := w/64-1
      let a := (acc[i]?.map Node.state).getD dummy
      let b := (acc[j]?.map Node.state).getD dummy
      acc := ⟨⟨a.src,b.dst,a.cost+b.cost⟩,0,[i,j]⟩ :: acc
  return ⟨rawEdges.toList,acc.reverse,data[0]!⟩

def buildRows (s : String) : Array Row := Id.run do
  let data := numbers s
  let mut i := 0
  let mut out := #[]
  for _ in [:data.size] do
    if i >= data.size then break
    let k := data[i]!
    if k < 16 then
      out := out.push (.arc k (signed data[i+1]!) (signed data[i+2]!)
        (500000*signed data[i+3]!) (500000*signed data[i+4]!) (signed data[i+5]!))
      i := i+6
    else
      let x := signed data[i+1]!
      let y := signed data[i+2]!
      let c := Nat.sqrt (131423^2 * (x*x+y*y).natAbs) + 1
      out := out.push (.rod ((k-16)%64) ((k-16)/64) (500000*x) (500000*y) c)
      i := i+3
  return out

elab "routeData%" s:str : term => do
  let p := buildProgram s.getString
  let ty := Lean.mkConst ``Bound
  let rawExpr ← Meta.mkListLit ty (p.input.map litBound)
  let nodes ← Meta.mkListLit (mkApp2 (mkConst ``Node) ty (mkConst ``Nat)) (p.code.map litNode)
  return mkApp3 (mkConst ``Program.mk) rawExpr nodes (mkNatLit p.anchor)

elab "rowData%" s:str : term =>
  Meta.mkListLit (mkConst ``Row) ((buildRows s.getString).toList.map litRow)
end DiskCover.ProjectionWords
