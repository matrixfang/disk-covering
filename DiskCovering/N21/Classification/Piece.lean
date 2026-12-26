import DiskCovering.N21.Classification.Sieve
import DiskCovering.N21.Classification.Words21
import DiskCovering.N21.Classification.WordTable
open Lean DiskCover.Compact DiskCover.ProofDag

namespace DiskCover.Compact

-- Each referenced state extends the current root by d triangles.
def extendState (root delta : Nat) : Nat :=
  let width := 15*(delta % 32)
  ((root >>> 5) <<< (width+5)) + delta - delta % 32 + (root%32 + delta % 32)

-- Odd codes are literal instructions. Even codes index the dictionary.
-- 1 is reserved for a radial proof encoded as seven zero-run streams.
def streamWords (s : String) : Array Nat := Id.run do
  let mut result := #[]
  let mut todo := 0
  let mut w := 0
  let mut offset := 4
  let mut length := 0
  for u in DiskCover.Digits.numbers s do
    if todo == 0 then
      if u == 1 then
        todo := 7
        w := 8
        offset := 4
      else
        result := result.push (if u%2 == 0 then dictionary[u/2]! else u/2)
    else
      let x := routes[u]!
      length := length + x%32
      if x < 16777216 then
        w := w + ((x >>> 5) <<< (offset+10+19*length))
        length := length+1
      else
        w := w + (((x-16777216)/32 + 32*length) <<< offset)
        offset := offset+10+19*length
        length := 0
        todo := todo-1
        if todo == 0 then result := result.push w
  return if todo == 0 then result else #[]

-- The number of slots only delimits a row. verifyRow checks its exact domain.
def splitRows (xs : Array Nat) : Array (List Nat) := Id.run do
  let mut out := #[]
  let mut i := 0
  for _ in [:xs.size] do
    if i == xs.size then break
    let w := xs[i]!
    let k := if w%16 == 0 then w >>> 14 else 0
    if i+k >= xs.size then return #[[]]
    out := out.push (xs.extract i (i+1+k)).toList
    i := i+1+k
  return out

elab "body%" s:str : term => do
  let rows := splitRows (streamWords s.getString)
  let ns := mkConst ``Nat
  let terms ← rows.toList.mapM fun r => Meta.mkListLit ns (r.map mkNatLit)
  Meta.mkListLit (mkApp (mkConst ``List [.zero]) ns) terms
end DiskCover.Compact
macro "piece13%" tag:num hdr:str s:str : command => do
  let a := DiskCover.Digits.numbers hdr.getString
  let name := mkIdent (Name.mkSimple ("piece" ++ toString tag.getNat))
  let closed := mkIdent `Closed
  let root := Syntax.mkNumLit (toString a[0]!)
  let mut typ ← `($closed (faces $root))
  let mut proof ← `(nilDB)
  let mut db ← `(([] : List (State 21)))
  let mut params : Array Ident := #[]
  for i in [:a[1]!] do
    let j := a[1]!-i-1
    let val := Syntax.mkNumLit (toString (extendState a[0]! a[j+2]!))
    let h := mkIdent (Name.mkSimple ("h" ++ toString j))
    params := params.push h
    typ ← `($closed (faces $val) → $typ)
    db ← `(faces $val :: $db)
    proof ← `(addDB $h $proof)
  let mut body ← `(DiskCover.Compact.certifyRows (quick13_eq _ _ _) ok13 (branchR _ _ _) (spansR _ _ _) read13
    (ws:=body% $s) (db:=$db) (by decide +kernel) $proof)
  for h in params do
    body ← `(fun $h => $body)
  `(theorem $name : $typ := $body
    #print axioms $name)
macro "piece14%" tag:num hdr:str s:str : command => do
  let a := DiskCover.Digits.numbers hdr.getString
  let name := mkIdent (Name.mkSimple ("piece" ++ toString tag.getNat))
  let closed := mkIdent `Closed
  let root := Syntax.mkNumLit (toString a[0]!)
  let mut typ ← `($closed (faces $root))
  let mut proof ← `(nilDB)
  let mut db ← `(([] : List (State 21)))
  let mut params : Array Ident := #[]
  for i in [:a[1]!] do
    let j := a[1]!-i-1
    let val := Syntax.mkNumLit (toString (extendState a[0]! a[j+2]!))
    let h := mkIdent (Name.mkSimple ("h" ++ toString j))
    params := params.push h
    typ ← `($closed (faces $val) → $typ)
    db ← `(faces $val :: $db)
    proof ← `(addDB $h $proof)
  let mut body ← `(DiskCover.Compact.certifyRows (quick14_eq _ _ _) ok14 (branch14 _ _) (spans14 _ _) read14
    (ws:=body% $s) (db:=$db) (by decide +kernel) $proof)
  for h in params do
    body ← `(fun $h => $body)
  `(theorem $name : $typ := $body
    #print axioms $name)
