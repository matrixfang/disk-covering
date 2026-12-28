import Lean

open Lean Elab Command

-- Each row lists a weight and all pairs carrying it. The initial matrix
-- and its successive rounded eliminations are ordinary integer literals.
elab "network22 " pre:ident n:num data:str : command => do
  let size := n.getNat
  let mut a := Array.replicate (size*size) (0:Int)
  for line in data.getString.splitOn ";" do
    let w :: pairs := line.splitOn " " | throwError "empty weight row"
    let some weight := w.toInt? | throwError "weight"
    for pair in pairs do
      let [i,j] := pair.splitOn "," | throwError "endpoints"
      let some u := i.toNat? | throwError "index"
      let some v := j.toNat? | throwError "index"
      unless u < v && v < size do throwError "out of range"
      a := a.set! (u*size+v) weight
  for i in [:size] do
    let mut rows := #[]
    for j in [i:size] do
      rows := rows.push <| (a.extract (j*size+j+1) (j*size+size)).toList
    let name := mkIdent (pre.getId.appendAfter (toString i))
    let text := toString rows.toList
    let .ok stx := Parser.runParserCategory (← getEnv) `term text | throwError "invalid matrix"
    let val : TSyntax `term := ⟨stx⟩
    elabCommand (← `(noncomputable def $name : $(mkIdent `Net) := $val))
    let p := rows[0]!.sum
    for j in [i+1:size] do
      for k in [j+1:size] do
        let next := a[j*size+k]! + (a[i*size+j]! * a[i*size+k]!) / p
        a := a.set! (j*size+k) next
