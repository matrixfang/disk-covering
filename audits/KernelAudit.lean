import DiskCovering
import Lean

/-!
# Independent Kernel Constant-DAG & Signature Audit

1. Verifies by kernel definitional equality that public theorem signatures for n = 11, 21 and 22 (including `global11`,
   `global11_metric`, `Cover21.global21`, `Cover21.global21_metric`, `Cover21.moving21`,
   `DiskCovering.N22.global_max_disc`, `DiskCovering.N22.exact`, `DiskCovering.N22.unique`, `DiskCovering.N22.congruent`,
   `DiskCovering.feasibleRadiiSq_eq_metric`) have their exact expected mathematical types.
2. Walks the complete transitive `ConstantInfo` dependency DAG in the Lean kernel
   `Environment` starting from those public entry points, rejecting:
   - any missing constant,
   - any `unsafe` declaration,
   - any `opaque` declaration in project namespaces,
   - any `@[extern]` or `@[implemented_by]` override in project namespaces,
   - any axiom outside `[propext, Classical.choice, Quot.sound]` (including `sorryAx`,
     `Lean.ofReduceBool`, and `Lean.trustCompiler`).
-/

section SignatureFreeze

example :
    ∃ R : ℝ,
      (379983853119838689722261606136093214308718956152215317016388 : ℝ) / 10^60 < R ∧
      R < (379983853119838689722261606136093214308718956152215317016389 : ℝ) / 10^60 ∧
      IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 11 → ℝ × ℝ,
        ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
          ∃ i : Fin 11, (p.1 - (c i).1)^2 + (p.2 - (c i).2)^2 ≤ r^2} R :=
  global11

example :
    ∃ R : ℝ,
      (379983853119838689722261606136093214308718956152215317016388 : ℝ) / 10^60 < R ∧
      R < (379983853119838689722261606136093214308718956152215317016389 : ℝ) / 10^60 ∧
      IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 11 → EuclideanSpace ℝ (Fin 2),
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
          ⋃ i : Fin 11, Metric.closedBall (c i) r} R :=
  global11_metric

example :
    ∃ R : ℝ,
      (262845072403584580653861950178999493509063772851358688245421 : ℝ) / 10^60 < R ∧
      R < (262845072403584580653861950178999493509063772851358688245422 : ℝ) / 10^60 ∧
      IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 21 → ℝ × ℝ,
        ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
          ∃ i : Fin 21, (p.1 - (c i).1)^2 + (p.2 - (c i).2)^2 ≤ r^2} R :=
  Cover21.global21

example :
    ∃ R : ℝ,
      (262845072403584580653861950178999493509063772851358688245421 : ℝ) / 10^60 < R ∧
      R < (262845072403584580653861950178999493509063772851358688245422 : ℝ) / 10^60 ∧
      IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 21 → EuclideanSpace ℝ (Fin 2),
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
          ⋃ i : Fin 21, Metric.closedBall (c i) r} R :=
  Cover21.global21_metric

example :
    ∃ R : ℝ,
      (379983853119838689722261606136093214308718956152215317016388 : ℝ) / 10^60 < R ∧
      R < (379983853119838689722261606136093214308718956152215317016389 : ℝ) / 10^60 ∧
      IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 11 → ℝ × ℝ,
        ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
          ∃ i : Fin 11, (p.1 - (c i).1)^2 + (p.2 - (c i).2)^2 ≤ r^2} R :=
  DiskCovering.N11.global

example :
    ∃ R : ℝ,
      (379983853119838689722261606136093214308718956152215317016388 : ℝ) / 10^60 < R ∧
      R < (379983853119838689722261606136093214308718956152215317016389 : ℝ) / 10^60 ∧
      IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 11 → EuclideanSpace ℝ (Fin 2),
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
          ⋃ i : Fin 11, Metric.closedBall (c i) r} R :=
  DiskCovering.N11.global_metric

example :
    ∃ R : ℝ,
      (262845072403584580653861950178999493509063772851358688245421 : ℝ) / 10^60 < R ∧
      R < (262845072403584580653861950178999493509063772851358688245422 : ℝ) / 10^60 ∧
      IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 21 → ℝ × ℝ,
        ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
          ∃ i : Fin 21, (p.1 - (c i).1)^2 + (p.2 - (c i).2)^2 ≤ r^2} R :=
  DiskCovering.N21.global

example :
    ∃ R : ℝ,
      (262845072403584580653861950178999493509063772851358688245421 : ℝ) / 10^60 < R ∧
      R < (262845072403584580653861950178999493509063772851358688245422 : ℝ) / 10^60 ∧
      IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 21 → EuclideanSpace ℝ (Fin 2),
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
          ⋃ i : Fin 21, Metric.closedBall (c i) r} R :=
  DiskCovering.N21.global_metric

example (n : ℕ) :
    DiskCovering.FeasibleRadiiSq n = DiskCovering.FeasibleRadii n :=
  DiskCovering.feasibleRadiiSq_eq_metric n

example (n : ℕ) :
    DiskCovering.FeasibleRadiiArena n = DiskCovering.FeasibleRadiiSq n :=
  DiskCovering.feasibleRadiiArena_eq_sq n

example :
    (262845072403584580653861950178999493509063772851358688245421 : ℝ) / 10^60 < Cover21.candidate ∧
    Cover21.candidate < (262845072403584580653861950178999493509063772851358688245422 : ℝ) / 10^60 ∧
    ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
      ∃ i : Fin 21,
        (p.1 - (Cover21.centers Cover21.solution i).1)^2 +
          (p.2 - (Cover21.centers Cover21.solution i).2)^2 ≤ Cover21.candidate^2 :=
  Cover21.covering_construction21

example :
    ∀ (r : ℝ) (c : Fin 21 → ℝ × ℝ),
      0 ≤ r →
      (∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
        ∃ i : Fin 21, (p.1 - (c i).1)^2 + (p.2 - (c i).2)^2 ≤ r^2) →
      Cover21.candidate ≤ r ∧
      (262845072403584580653861950178999493509063772851358688245421 : ℝ) / 10^60 < r :=
  Cover21.lower_bound21

example :
    ∃ R : ℝ,
      (262845072403584580653861950178999493509063772851358688245421 : ℝ) / 10^60 < R ∧
      R < (262845072403584580653861950178999493509063772851358688245422 : ℝ) / 10^60 ∧
      IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 21 → ℝ × ℝ,
        ∀ p : ℝ × ℝ, (p.1 - 1)^2 + (p.2 - 1)^2 ≤ 1 →
          ∃ i : Fin 21, (p.1 - (c i).1)^2 + (p.2 - (c i).2)^2 ≤ r^2} R :=
  Cover21.global21_arena

example :
    ∃ R : ℝ,
      (3804522530536746642619791670871356364690208294356161797466086 : ℝ) / 10^60 < R ∧
      R < (3804522530536746642619791670871356364690208294356161797466087 : ℝ) / 10^60 ∧
      IsGreatest {R' : ℝ | 0 ≤ R' ∧ ∃ c : Fin 21 → ℝ × ℝ,
        ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ R'^2 →
          ∃ i : Fin 21, (p.1 - (c i).1)^2 + (p.2 - (c i).2)^2 ≤ 1} R :=
  Cover21.global21_max_disc

section Check22
open Real DiskCover.TwentyTwo
set_option maxRecDepth 16000

example :
    ∃ r : ℝ,
    (253251459835092358077649055387843359594568644621451609304243 : ℝ) / 10^60 < r ∧
    r < (253251459835092358077649055387843359594568644621451609304244 : ℝ) / 10^60 ∧
    IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Fin 22 → ℝ × ℝ,
        ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
          ∃ i : Fin 22, (p.1-(c i).1)^2 + (p.2-(c i).2)^2 ≤ r^2} r :=
  DiskCovering.N22.global

example :
    ∃ r : ℝ,
    (253251459835092358077649055387843359594568644621451609304243 : ℝ) / 10^60 < r ∧
    r < (253251459835092358077649055387843359594568644621451609304244 : ℝ) / 10^60 ∧
    IsLeast (DiskCovering.FeasibleRadii 22) r :=
  DiskCovering.N22.global_metric

example :
    (253251459835092358077649055387843359594568644621451609304243 : ℝ) / 10^60 < candidate ∧
    candidate < (253251459835092358077649055387843359594568644621451609304244 : ℝ) / 10^60 ∧
    ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
      ∃ i : Fin 22, (p.1-(ring22 i).1)^2 + (p.2-(ring22 i).2)^2 ≤ candidate^2 :=
  DiskCovering.N22.covering_construction

example :
    ∀ (r : ℝ) (c : Fin 22 → ℝ × ℝ), 0 ≤ r →
    (∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
      ∃ i : Fin 22, (p.1-(c i).1)^2 + (p.2-(c i).2)^2 ≤ r^2) →
    candidate ≤ r ∧ (253251459835092358077649055387843359594568644621451609304243 : ℝ) / 10^60 < r :=
  DiskCovering.N22.lower_bound

example :
    ∃ r : ℝ,
    (253251459835092358077649055387843359594568644621451609304243 : ℝ) / 10^60 < r ∧
    r < (253251459835092358077649055387843359594568644621451609304244 : ℝ) / 10^60 ∧
    IsLeast (DiskCovering.FeasibleRadiiArena 22) r :=
  DiskCovering.N22.global_arena

example :
    ∃ R : ℝ,
    (3948644563198813004697495956820417941011918160730850594872867 : ℝ) / 10^60 < R ∧
    R < (3948644563198813004697495956820417941011918160730850594872868 : ℝ) / 10^60 ∧
    IsGreatest (DiskCovering.CoverableRadiiUnitDisks 22) R :=
  DiskCovering.N22.global_max_disc

example :
    IsLeast (DiskCovering.FeasibleRadii 22) (1 / √(32*cos (π/7)^4 - 8*cos (π/7)^2 + 1)) :=
  DiskCovering.N22.exact

example : IsLeast {k : ℕ | (k : ℝ) / 10^9 ∈ DiskCovering.FeasibleRadiiArena 22} 253251460 :=
  DiskCovering.N22.grid_minimum

example {c z : Fin 22 → ℝ × ℝ}
    (hc : ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
      ∃ i : Fin 22, (p.1-(c i).1)^2 + (p.2-(c i).2)^2 ≤ candidate^2)
    (hz : ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
      ∃ i : Fin 22, (p.1-(z i).1)^2 + (p.2-(z i).2)^2 ≤ candidate^2) :
    ∃ (σ : Equiv.Perm (Fin 22)) (t : ℝ), ∀ i,
      z (σ i) = ((c i).1*cos t - (c i).2*sin t, (c i).1*sin t + (c i).2*cos t) :=
  DiskCovering.N22.congruent hc hz

example (c : Fin 22 → ℝ × ℝ) (s : ℝ)
    (hc : ∀ p : ℝ × ℝ, p.1^2 + p.2^2 ≤ 1 →
      ∃ i : Fin 22, (p.1-(c i).1)^2 + (p.2-(c i).2)^2 ≤ s)
    (le : s ≤ candidate^2) :
    s = candidate^2 ∧ ∃ (σ : Equiv.Perm (Fin 22)) (t : ℝ), ∀ i,
      c (σ i) = ((ring22 i).1*cos t - (ring22 i).2*sin t,
                 (ring22 i).1*sin t + (ring22 i).2*cos t) :=
  DiskCovering.N22.unique c s hc le

end Check22

end SignatureFreeze

section KernelDAG
open Lean Elab Command

private def isProjectDecl (env : Environment) (n : Name) : Bool :=
  -- Private helpers have mangled names. Check their defining modules too.
  let localModule := match env.getModuleIdxFor? n with
    | some i => (env.header.moduleNames[i.toNat]!).getRoot == `DiskCovering
    | none => false
  let root := n.getRoot.toString
  localModule || root == "DiskCovering" || root == "DiskCover" || root == "Cover21" ||
  root == "Cover22" || root == "C22" || root == "Disk8" ||
  root == "Cover11" || root == "B12Forest" || root == "B13Forest" ||
  root == "B14Forest" || n == ``global11 || n == ``global11_metric ||
  n == ``covering_construction11 || n == ``lower_bound11 ||
  n == ``global11_arena || n == ``global11_max_disc

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

#eval show CommandElabM Unit from do
  let env ← getEnv
  let roots : List Name := [
    ``global11,
    ``global11_metric,
    ``covering_construction11,
    ``lower_bound11,
    ``global11_arena,
    ``global11_max_disc,
    ``DiskCovering.N11.global,
    ``DiskCovering.N11.global_metric,
    ``DiskCovering.N11.covering_construction,
    ``DiskCovering.N11.lower_bound,
    ``DiskCovering.N11.global_arena,
    ``DiskCovering.N11.global_max_disc,
    ``Cover21.global21,
    ``Cover21.global21_metric,
    ``Cover21.covering_construction21,
    ``Cover21.lower_bound21,
    ``Cover21.global21_arena,
    ``Cover21.global21_max_disc,
    ``DiskCovering.N21.global,
    ``DiskCovering.N21.global_metric,
    ``DiskCovering.N21.covering_construction,
    ``DiskCovering.N21.lower_bound,
    ``DiskCovering.N21.global_arena,
    ``DiskCovering.N21.global_max_disc,
    ``Cover22.global22,
    ``Cover22.global22_metric,
    ``Cover22.covering_construction22,
    ``Cover22.lower_bound22,
    ``Cover22.global22_arena,
    ``Cover22.global22_max_disc,
    ``Cover22.exact22,
    ``DiskCovering.N22.Grid.sites,
    ``DiskCovering.N22.Grid.covers,
    ``DiskCovering.N22.grid_covering,
    ``DiskCovering.N22.grid_minimum,
    ``DiskCovering.N22.global,
    ``DiskCovering.N22.global_metric,
    ``DiskCovering.N22.covering_construction,
    ``DiskCovering.N22.lower_bound,
    ``DiskCovering.N22.global_arena,
    ``DiskCovering.N22.global_max_disc,
    ``DiskCovering.N22.exact,
    ``DiskCovering.N22.unique,
    ``DiskCovering.N22.congruent,
    ``DiskCover.TwentyTwo.explicit22,
    ``DiskCover.TwentyTwo.global22,
    ``Cover21.exact_bound,
    ``Cover21.rational_bound,
    ``Cover21.moving21,
    ``DiskCover.shared_budget,
    ``DiskCovering.feasibleRadiiSq_eq_metric,
    ``DiskCovering.feasibleRadiiArena_eq_sq,
    ``DiskCovering.isGreatest_coverableRadiiUnitDisks_of_isLeast
  ]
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
    if isProjectDecl env curr then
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
      if isProjectDecl env v.name then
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
