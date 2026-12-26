import DiskCovering.N21.Classification.Digits
open Lean Elab Term

namespace DiskCover.ProbeCode
def signed (n : Nat) : Int := if n%2=0 then (n/2 : Nat) else -((n/2+1 : Nat) : Int)

-- Preorder. Each split binds the next witness for exactly five branches.
def body (ns : Array Nat) : String := Id.run do
  let mut out := ""
  let mut stack : List (Nat × Nat) := []
  let mut i := 0
  for _ in [:ns.size] do
    if i == ns.size then break
    if let (v,_)::_ := stack then out := out ++ "(fun v" ++ toString v ++ " => "
    let tag := ns[i]!
    if tag == 0 then
      out := out ++ "(split5 cov (" ++ toString (signed ns[i+1]!) ++ ", " ++
        toString (signed ns[i+2]!) ++ ") (by decide +kernel)\n"
      stack := (ns[i+3]!,5)::stack
      i := i+4
    else
      let v := stack.head!.1
      let a := tag-1
      let mut b := v
      let mut coeff := "1 1 0"
      if a == 0 then
        b := ns[i+2]!
        coeff := toString ns[i+3]! ++ " " ++ toString ns[i+4]! ++ " " ++ toString ns[i+5]!
      out := out ++ "(clash v" ++ toString (if a == 0 then ns[i+1]! else a-1) ++ " v" ++
        toString b ++ " v" ++ toString v ++ " " ++ coeff ++ " (by decide +kernel))"
      i := i + (if a == 0 then 6 else 1)
      for _ in [:stack.length] do
        let (w,k) := stack.head!
        stack := stack.tail!
        out := out ++ ")"
        if k > 1 then
          stack := (w,k-1)::stack
          break
        out := out ++ ")"
      out := out ++ "\n"
  return if stack.isEmpty && i == ns.size then out else ""

elab "probeTree%" s:str : term => do
  let text := body (DiskCover.Digits.numbers s.getString)
  match Parser.runParserCategory (← getEnv) `term text with
  | .error e => throwError "{e}"
  | .ok t => elabTerm t none
end DiskCover.ProbeCode
