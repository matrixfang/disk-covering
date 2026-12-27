import DiskCovering.N22.Certificates.Sieve22
import DiskCovering.N22.Classification.Tree14

namespace DiskCover.TwentyTwo.Tree14
open C22
deriving instance Lean.ToExpr for Bridge
deriving instance Lean.ToExpr for Hit14
local instance : Lean.ToExpr AngleDag.Bound where
  toTypeExpr := Lean.mkConst ``AngleDag.Bound
  toExpr a := Lean.mkApp3 (Lean.mkConst ``AngleDag.Bound.mk) (Lean.toExpr a.src) (Lean.toExpr a.dst) (Lean.toExpr a.cost)
deriving instance Lean.ToExpr for Ticket
def ray (L : Faces) (v : Nat) (es : Array Step) : Nat × List (WalkStep 22) :=
  let path := C22.negative 14 es
  (path.head!.src, path.map fun e =>
    let i := e.src
    let h := (e.dst+13)%14
    let x := e.via
    let t : Option (Ticket 22) :=
      if x == 22 then none
      else if x == 23 then some (.direct (link L i h))
      else if x == 24 then some (.center (link L i v) (link L h v))
      else some (.via (Fin.ofNat 22 x) (link L i x) (link L h x))
    (⟨i,e.dst,e.cost*1000⟩,t))

def raysFor (L : Faces) (shared : Bool) : Rays 22 :=
  let p := neighbors L
  let es := C22.arcs 14 p
  if shared then List.replicate 8 (ray L 14 es)
  else (List.range 8).map fun j => ray L (j+14) (es ++ C22.arcs 14 p (j+14))
deriving instance Lean.ToExpr for Tree
instance : Inhabited Tree := ⟨.ref 0⟩
partial def readTree (L : Faces) : Get Tree := do
  let (src,pos) ← get
  if pos >= src.size then return .ref 0
  let z ← byte
  if z >= 32 then
    let u := select L.head! ((z-32)/48)
    let v := select L.head! ((z-32)/16%3)
    let w := Fin.ofNat 22 (z%16)
    let i := min u w
    let j := max u w
    return .far ⟨i,j,v,link L i v,link L j v⟩
  match z with
  | 0 =>
    let i ← site
    let j ← site
    let (m,mask) := domain 14 i j L
    let mut ks := []
    for k in [:22] do
      if mask.testBit k then
        let h := Fin.ofNat 22 k
        ks := (h,← readTree ((i,j,h)::L)) :: ks
    return .split i j m ks.reverse
  | 3 => return .order (← tips L 14) (← byte)
  | 4 => return .pattern ⟨← byte,← byte,← fin 14,(← byte) == 1,(← nums).map (Fin.ofNat 22),← nums⟩
  | 5 => return .ref (← byte)
  | 2 =>
    let [i,j,k,l,x,y] := crossing 14 L | return .target
    return .cross i j k l x y (link L i (if x == i then k else x)) (link L k x)
      (link L j (if y == j then l else y)) (link L l y)
  | 6 => return .target
  | 7 => return .budget (← (List.range ((← byte)/2)).mapM fun _ => do return (← site,← site))
  | _ => return .origin (raysFor L (z == 9))
elab "row14%" s:str : term => do
  let bs := binary s.getString
  let (f,st) := faces.run (bs,0)
  let (t,_,n) := (readTree f).run st
  unless n == bs.size do throwError "invalid piece length"
  return Lean.toExpr (f,t)

theorem glue {x : Faces} {xs : List Faces} (a : Closed x) (c : ∀ y ∈ xs, Closed y) :
    ∀ y ∈ x::xs, Closed y := by rw [List.forall_mem_cons]; exact ⟨a,c⟩

open Lean in
macro "forest14%" code:str : command => do
  let data := unpack code.getString
  let mut state := (data,0)
  let mut cmds := #[]
  let id := fun (k : String) (n : Nat) => mkIdent (Name.mkSimple (k ++ toString n))
  for _ in [:data.size] do
    if state.2 == data.size then break
    let ((n,refs,s),next) := nextBlock.run state
    state := next
    let name := id "piece" n
    let doneName := id "closed" n
    let text := Syntax.mkStrLit s
    let mut db ← `(([] : List Faces))
    let mut proof ← `(show ∀ y ∈ ([] : List Faces), Closed y by simp)
    for r in refs.reverse do
      let a := id "piece" r
      let c := id "closed" r
      db ← `($a.1 :: $db)
      proof ← `(glue $c $proof)
    cmds := cmds.push (← `(noncomputable def $name : Faces × DiskCover.TwentyTwo.Tree14.Tree := row14% $text))
    cmds := cmds.push (← `(theorem $doneName : Closed $name.1 :=
      checked (refs:=$db) (fuel:=32) (t:=$name.2) $proof (by decide +kernel)))
  if state.2 != data.size then Macro.throwError "truncated forest"
  return ⟨mkNullNode cmds⟩
end DiskCover.TwentyTwo.Tree14
