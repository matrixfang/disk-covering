import DiskCovering.N22.Certificates.Sieve22
import DiskCovering.N22.Classification.Tree13

namespace DiskCover.TwentyTwo.Tree13
open C22
deriving instance Lean.ToExpr for Bridge
deriving instance Lean.ToExpr for Hit13
deriving instance Lean.ToExpr for RejectOrigin
def vetoCode : Get RejectOrigin := do
  let k ← byte
  let r : Bridge := ⟨← site,← site,← site,← byte,← byte⟩
  if k == 0 then return .pair r
  return .apart r (← site) (← byte) (← byte)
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
    let (m,mask) := domain 13 i j L
    let mut ks := []
    for k in [:22] do
      if mask.testBit k then
        let h := Fin.ofNat 22 k
        ks := (h,← readTree ((i,j,h)::L)) :: ks
    return .split i j m ks.reverse
  | 3 => return .order (← tips L 13) (← byte)
  | 4 => return .pattern ⟨← byte,← fin 13,(← byte) == 1,(← nums).map (Fin.ofNat 22),← nums⟩
  | 5 => return .ref (← byte)
  | 8 => return .disjoint ⟨← site,← site,← site,← byte,← byte⟩ ⟨← site,← site,← site,← byte,← byte⟩ (← byte)
  | _ => return .origin (← (List.range 9).mapM fun _ => vetoCode)
elab "row13%" s:str : term => do
  let bs := binary s.getString
  let (f,st) := faces.run (bs,0)
  let (t,_,n) := (readTree f).run st
  unless n == bs.size do throwError "invalid piece length"
  return Lean.toExpr (f,t)

theorem glue {x : Faces} {xs : List Faces} (a : Closed x) (c : ∀ y ∈ xs, Closed y) :
    ∀ y ∈ x::xs, Closed y := by rw [List.forall_mem_cons]; exact ⟨a,c⟩

open Lean in
macro "forest13%" code:str : command => do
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
    cmds := cmds.push (← `(noncomputable def $name : Faces × DiskCover.TwentyTwo.Tree13.Tree := row13% $text))
    cmds := cmds.push (← `(theorem $doneName : Closed $name.1 :=
      checked (refs:=$db) (fuel:=32) (t:=$name.2) $proof (by decide +kernel)))
  if state.2 != data.size then Macro.throwError "truncated forest"
  return ⟨mkNullNode cmds⟩
end DiskCover.TwentyTwo.Tree13
