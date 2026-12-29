import LocalProjection

-- Expand only numeric data. The ordinary Row checker proves the length bound.
namespace DiskCover.Rod23
open Lean Elab Term

private def expandRod (r i j u v : Nat) : Expr :=
  let x : Int := (u : Int) - 2000
  let y : Int := (v : Int) - 2000
  let c := Nat.sqrt (r*r*(x.natAbs^2 + y.natAbs^2)) + 1
  mkAppN (mkConst ``DiskCover.LocalProjection.Row.rod)
    #[mkNatLit i, mkNatLit j, toExpr (500000*x), toExpr (500000*y), toExpr (c : Int)]

elab "rod23% " i:num j:num x:num y:num : term =>
  return expandRod 125000 i.getNat j.getNat x.getNat y.getNat

elab "zone23% " i:num j:num x:num y:num : term =>
  return expandRod 124977 i.getNat j.getNat x.getNat y.getNat

end DiskCover.Rod23
