import DiskCovering.N22.Certificates.Codec22
import DiskCovering.N21.Classification.AngleProjection

namespace DiskCover.Trail22
open AngleDag ProofDag LocalProjection C22
abbrev Trace := List Bound × List (Node Bound ℕ) × ℕ

private def scalar : Get Int := do
  let mut z := 0
  let mut m := 1
  for _ in [:10] do
    let u ← byte
    z := z + m*(u%128)
    if u < 128 then break
    m := m*128
  return if z%2 == 0 then (z/2:Nat) else -((z/2+1:Nat):Int)

private def route : Get (Trace × Array Bound) := do
  let anchor ← byte
  let costs : Array Int := #[0,10000000,816000,1691000,2747000,-9184000,-8309000,-7253000]
  let mut raw : Array Bound := #[]
  for _ in [:(← byte)] do
    let k ← byte
    raw := raw.push ⟨k/16,k%16,costs[← byte]!⟩
  let mut vs : Array Bound := #[]
  let mut ns : List (Node Bound ℕ) := []
  let dummy : Bound := ⟨0,0,0⟩
  for _ in [:(← byte)] do
    let w ← byte
    if w < 128 then
      let e := raw[w]?.getD dummy
      vs := vs.push e
      ns := ⟨e,w,[]⟩ :: ns
    else
      let x := w-128
      let y ← byte
      let p := vs[vs.size-1-x]?.getD dummy
      let q := vs[vs.size-1-y]?.getD dummy
      let e : Bound := ⟨p.src,q.dst,p.cost+q.cost⟩
      vs := vs.push e
      ns := ⟨e,0,[x,y]⟩ :: ns
  return ((raw.toList,ns.reverse,anchor),vs)

-- Edges point into the site nodes. The last vector at each site balances the previous ones.
private def rows (b : Nat) (fs : List (List Nat)) (vs : Array Bound) : Get (List Row) := do
  let mut es := #[]
  for i in [:b] do
    es := es.push (i,b+i)
    es := es.push (i,b+(i+b-1)%b)
  for (face,i) in fs.zipIdx do
    for j in face do es := es.push (b+22+i,b+j)
  let mut last := Array.replicate (b+22) 0
  for k in [:es.size] do last := last.set! es[k]!.2 k
  let mut sx : Array Int := Array.replicate (b+22) 0
  let mut sy := sx
  let mut rs : List Row := []
  for k in [:es.size] do
    let (i,j) := es[k]!
    let x ← if last[j]! == k then pure (-sx[j]!) else scalar
    let y ← if last[j]! == k then pure (-sy[j]!) else scalar
    if x != 0 || y != 0 then
      let price := Nat.sqrt (126626^2*(x*x+y*y).natAbs)+1
      rs := .rod i j (500000*x) (500000*y) price :: rs
      sx := sx.set! j (sx[j]!+x)
      sy := sy.set! j (sy[j]!+y)
      if i < b then
        sx := sx.set! i (sx[i]!+x)
        sy := sy.set! i (sy[i]!+y)
  let dummy : Bound := ⟨0,0,0⟩
  for i in [:b] do
    if sx[i]! != 0 || sy[i]! != 0 then
      let lo := vs[← byte]?.getD dummy
      let hi := vs[← byte]?.getD dummy
      rs := .arc i lo.cost hi.cost (500000*sx[i]!) (500000*sy[i]!) (← scalar) :: rs
  return rs.reverse

abbrev Batch := List (List (List Nat)) × List Trace × List (List Row)
private def batch (b : Nat) : Get Batch := do
  let mut pats := []
  let mut traces := []
  let mut db := []
  for _ in [:(← byte)] do
    let fs ← (List.range (← byte)).mapM fun _ => do return [← byte,← byte,← byte]
    let (t,vs) ← route
    pats := fs :: pats
    traces := t :: traces
    db := (← rows b fs vs) :: db
  return (pats.reverse,traces.reverse,db.reverse)

deriving instance Lean.ToExpr for Bound
deriving instance Lean.ToExpr for Node
deriving instance Lean.ToExpr for Row
elab "trail22%" n:num code:str : term => do
  let d := unpack code.getString
  let (t,_,k) := (batch n.getNat).run (d,0)
  unless k == d.size do throwError "trailing projection data"
  return Lean.toExpr t
end DiskCover.Trail22
