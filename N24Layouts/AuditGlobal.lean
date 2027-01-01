import Global24
import Lean

-- This type check expands coverage, rotations, the permutation and the five tests.
open DiskCover Cover24 Real
example (z : Fin 24 → ℝ × ℝ) :
    (∀ p : ℝ × ℝ, p.1^2+p.2^2 ≤ 1 → ∃ i : Fin 24,
      (p.1-(z i).1)^2+(p.2-(z i).2)^2 ≤ solution 114) ↔
    ∃ (a : ℝ) (σ : Equiv.Perm (Fin 24)) (w : ℝ × ℝ),
      (fun i => (cos a*(z (σ i)).1+sin a*(z (σ i)).2,
                 cos a*(z (σ i)).2-sin a*(z (σ i)).1)) =
      (fun i => if i = 19 then w else centers solution i) ∧
      ∀ k : Fin 5,
        let u := centers solution (![23,18,14,0,20] k)
        let v := centers solution (![18,14,0,20,23] k)
        let t := Real.sqrt (solution 114 / ((u.1-v.1)^2+(u.2-v.2)^2) - 1/4)
        ((u.1+v.1)/2 - t*(v.2-u.2) - w.1)^2 +
        ((u.2+v.2)/2 + t*(v.1-u.1) - w.2)^2 ≤ solution 114 :=
  Cover24.optimalLayouts24 z

#print axioms Cover24.optimalLayouts24

-- Adapted from matrixfang audits/KernelAudit24.lean, with the single new root.
namespace KernelDAG
open Lean Elab Command

private def isProjectDecl (n : Name) : Bool :=
  let root := (privateToUserName? n |>.getD n).getRoot.toString
  ["Cover24", "DiskCover", "Cover21", "Cover11", "Disk8"].contains root

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

#eval show CommandElabM Unit from do
  let env ← getEnv
  let roots : List Name := [``Cover24.optimalLayouts24]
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
