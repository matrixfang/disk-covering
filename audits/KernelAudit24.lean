import Statement
import Lean

open DiskCover DiskCover.TwentyFour Cover24
example (r : ℝ) :
    (0 ≤ r ∧ ∃ z : Fin 24 → ℝ × ℝ, ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
      ∃ i : Fin 24, (p.1 - (z i).1)^2 + (p.2 - (z i).2)^2 ≤ r^2) ↔
    Real.sqrt (solution 114) ≤ r := Cover24.Micro.feasible24 r
example : IsLeast {r : ℝ | 0 ≤ r ∧ ∃ z : Fin 24 → ℝ × ℝ,
    ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
      ∃ i : Fin 24, (p.1 - (z i).1)^2 + (p.2 - (z i).2)^2 ≤ r^2}
    (Real.sqrt (solution 114)) := (Cover24.Micro.sharp24.2 solution root.1 root.2).2

namespace KernelDAG
open Lean Elab Command

private def isProjectDecl (n : Name) : Bool :=
  let root := (privateToUserName? n |>.getD n).getRoot.toString
  ["Cover24", "DiskCover", "Cover21", "Cover11", "Disk8"].contains root

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

#eval show CommandElabM Unit from do
  let env ← getEnv
  let roots : List Name := [``DiskCovering.N24.global, ``DiskCovering.N24.global_metric,
    ``DiskCovering.N24.exact, ``DiskCovering.N24.global_arena, ``DiskCovering.N24.max_disc,
    ``Cover24.Micro.sharp24, ``Cover24.Micro.sharpLower,
    ``Cover24.Micro.farPoint, ``Cover24.Micro.feasible24]
  let mut visited : Std.HashSet Name := {}
  let mut queue : Array Name := roots.toArray
  let mut axiomsFound : Std.HashSet Name := {}
  let mut projectCount : Nat := 0
  while h : queue.size > 0 do
    let curr := queue.back
    queue := queue.pop
    if visited.contains curr then
      continue
    visited := visited.insert curr
    let some info := env.find? curr
      | throwError "Kernel audit FAILED: missing constant `{curr}`"
    if info.isUnsafe then
      throwError "Kernel audit FAILED: unsafe declaration `{curr}` reachable"
    if isProjectDecl curr then
      projectCount := projectCount + 1
      if Lean.isExtern env curr then
        throwError "Kernel audit FAILED: @[extern] declaration `{curr}` reachable"
      let isAutoCtorIdx := match curr with | .str _ "ctorIdx" => true | _ => false
      if !isAutoCtorIdx && (Lean.Compiler.implementedByAttr.getParam? env curr).isSome then
        throwError "Kernel audit FAILED: @[implemented_by] declaration `{curr}` reachable"
    match info with
    | .axiomInfo v =>
      axiomsFound := axiomsFound.insert v.name
      if !allowedAxioms.contains v.name then
        throwError "Kernel audit FAILED: disallowed axiom `{v.name}`"
    | .opaqueInfo v =>
      if isProjectDecl v.name then
        throwError "Kernel audit FAILED: project opaque declaration `{v.name}`"
    | _ => pure ()
    for c in info.type.getUsedConstants do
      if !visited.contains c then
        queue := queue.push c
    if let some val := info.value? (allowOpaque := true) then
      for c in val.getUsedConstants do
        if !visited.contains c then
          queue := queue.push c
  let axList := axiomsFound.toList.map toString |>.mergeSort (· < ·)
  IO.println s!"Kernel DAG audit passed: {visited.size} total constants ({projectCount} project constants), axioms = {axList}"

end KernelDAG
