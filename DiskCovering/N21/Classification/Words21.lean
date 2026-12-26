import DiskCovering.N21.Classification.Stream
namespace DiskCover.Compact
open Plantri Frontier

-- All decoded data, including variable-length paths, go back through the geometric rules.
def field (x i : ℕ) := (x >>> (5*i)) % 32
def site (x i : ℕ) : Fin 21 := Fin.ofNat 21 (field x i)
def orderData (x : ℕ) := (List.range (field x 1)).map fun i =>
  if field x (2+2*i) = 31 then none else some (site x (2+2*i), field x (3+2*i))
def jobs (x : ℕ) := (List.range (field x 0)).map fun i =>
  (site x (1+2*i),site x (2+2*i))
def paths : ℕ → ℕ → List (ℕ × List ℕ)
  | 0,_ => []
  | k+1,x =>
    let size := field x 1
    (field x 0, (List.range size).map fun i => (x >>> (10+19*i)) % 524288) ::
      paths k (x >>> (10+19*size))

def read14 (w : ℕ) : Cmd 21 (Action 21) :=
  let x := w >>> 4
  let f := field x
  let v := site x
  match w % 16 with
  | 0 => .fork (v 0) (v 1)
  | 1 => .use x
  | 2 => .leaf (.motif ⟨x%1024,Fin.ofNat 14 (f 2), f 3 != 0, fun i => v (4+i.val)⟩)
  | 3 => .leaf (.cross (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (f 6) (f 7) (f 8) (f 9))
  | 4 => .leaf (.order (orderData x) (f 0))
  | 5 => .leaf (.budget (jobs x))
  | 6 => .leaf (.localCut (.wings (v 0) (v 1) (v 2) (v 3) (v 4) (f 5) (f 6) (f 7) (f 8)))
  | 7 => .leaf (.localCut (.four (Fin.ofNat 14 (f 0)) (f 1 != 0) (v 2) (f 3) (f 4) (f 5) (f 6)))
  | 8 => .leaf (.radial (unpack (paths 7 x)))
  | _ => .use 100000000

def read13 (w : ℕ) : Cmd 21 (RimForest.Act 13 21) :=
  let x := w >>> 4
  let f := field x
  let v := site x
  match w % 16 with
  | 0 => .fork (v 0) (v 1)
  | 1 => .use x
  | 2 => .leaf (.motif ⟨x%1024,Fin.ofNat 13 (f 2), f 3 != 0, fun i => v (4+i)⟩)
  | 3 => .leaf (.cross (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (f 6) (f 7) (f 8) (f 9))
  | 4 => .leaf (.order (orderData x) (f 0))
  | 5 => .leaf (.budget (jobs x))
  | 9 => .leaf .keep
  | _ => .use 100000000

def faces (x : ℕ) : State 21 :=
  (List.range (field x 0)).map fun i => (site x (3*i+1),site x (3*i+2),site x (3*i+3))
#print axioms read14
#print axioms read13
end DiskCover.Compact

namespace DiskCover.Compact
open Lean Elab Term
-- Short radial codes (0,1) are common. Expand before kernel checking.
def expandPath : ℕ → ℕ → ℕ × ℕ
  | 0,x => (0,x)
  | n+1,x =>
    let tag := x%4
    let b := if tag<2 then 0 else if tag=2 then 8 else 19
    let a := if tag<2 then tag else (x >>> 2) % (1 <<< b)
    let (tail,rest) := expandPath n (x >>> (2+b))
    (a + (tail <<< 19),rest)
def expandRays : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,x =>
    let k := field x 1
    let (p,r) := expandPath k (x >>> 10)
    x%1024 + (p <<< 10) + (expandRays n r <<< (10+19*k))
elab "packedStream[" ws:num,* "]" : term =>
  Meta.mkListLit (mkConst ``Nat) (ws.getElems.toList.map fun w =>
    let x := w.getNat
    mkNatLit (if x%16=8 then 8+16*expandRays 7 (x >>> 4) else x))
end DiskCover.Compact
