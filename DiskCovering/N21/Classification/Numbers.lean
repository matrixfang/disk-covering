import DiskCovering.N21.Classification.Digits
open Lean Elab Command
namespace DiskCover.NumberCode
def sint (w : Nat) : Int := if w%2 == 0 then (w/2 : Nat) else -((w/2+1 : Nat) : Int)
def coord (j : Nat) := if j == 172 then "_" else toString j

def jacRow (cs : Array Nat) (a : Array Nat) : String := Id.run do
  let mut pairs := #[]
  for k in [:a.size/2] do
    let i := a[k*2]!
    let w := a[k*2+1]!
    pairs := pairs.push ("(" ++ toString i ++ ", " ++ toString (sint cs[w]!) ++ ")")
  return "[" ++ String.intercalate ", " pairs.toList ++ "]"

def tableText (cs js : Array Nat) : String := Id.run do
  let mut t := "def jac : I → Row\n"
  let mut i := 0
  for k in [:173] do
    let j := i + 1 + 2*js[i]!
    t := t ++ "  | " ++ coord k ++ " => " ++ jacRow cs (js.extract (i+1) j) ++ "\n"
    i := j
  return if i == js.size then t else ""

def inverseText (d a : Array Nat) : String := Id.run do
  let mut t := "def packed : I → ℕ\n"
  for k in [:173] do
    let mut row := 0
    for j in [:173] do
      let w := a[k*173+j]!
      let u := d[w/2]!
      let col := if w%2 == 0 then 50000000000000+u else 50000000000000-u
      row := row*100000000000000+col
    t := t ++ "  | " ++ coord k ++ " => " ++ toString row ++ "\n"
  return if a.size == 173*173 then t else ""

def emit (t : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command t with
  | .ok cmd => elabCommand cmd
  | .error e => throwError "{e}"

open DiskCover.Digits
elab "matrixJac%" s:str t:str : command =>
  emit (tableText (numbers s.getString) (numbers t.getString))
elab "matrixInv%" s:str t:str : command =>
  emit (inverseText (numbers s.getString) (numbers t.getString))

def poly (xs : Array Nat) (v : String) : String := Id.run do
  let mut terms := #[]
  for k in [:xs.size/3] do
    let mut s := "(" ++ toString (sint xs[k*3]!) ++ ")"
    for j in [1:3] do
      let a := xs[k*3+j]!
      if a > 0 then s := s ++ " * " ++ v ++ " " ++ toString (a-1)
    terms := terms.push s
  return String.intercalate " + " terms.toList

def mids (a : Array Nat) := String.intercalate ", " (a.toList.map fun k => "m" ++ toString k)
elab "quadratic%" idx:num coeffs:str data:str row:str ma:str mb:str : command => do
  let i := idx.getNat
  let xs := numbers data.getString
  let m := mids (numbers ma.getString)
  let z := mids (numbers mb.getString)
  let js := jacRow (numbers coeffs.getString) (numbers row.getString)
  emit s!"theorem residual{i} : |F mid {i}| ≤ 1/10^75 := by\n  change |{poly xs "mid"}| ≤ 1/10^75\n  norm_num [{m}]"
  let mut aux := ""
  let mut hs := ""
  let mut k := 0
  for l in [:xs.size/3] do
    if xs[3*l+2]! > 0 then
      aux := aux ++ s!"  have h{k} := abs_le.mp (term_error hx hz {xs[3*l+1]!-1} {xs[3*l+2]!-1})\n"
      hs := hs ++ s!", h{k}"
      k := k+1
  if z != "" then aux := aux ++ "  simp only [" ++ z ++ "] at *\n"
  emit ("theorem remainder" ++ toString i ++ " {x z : Z} (hx : x ∈ box) (hz : z ∈ box) :\n" ++
    s!"    |F x {i} - F z {i} - J (x-z) {i}| ≤ 1/10^55 * ‖x-z‖ := by\n" ++
    s!"  change |({poly xs "x"}) - ({poly xs "z"}) - evalR (x-z) {js}| ≤ _\n" ++ aux ++
    "  norm_num [evalR,Pi.sub_apply]\n  rw [abs_le]\n  constructor <;> linarith only [norm_nonneg (x-z)" ++ hs ++ "]")
end DiskCover.NumberCode
