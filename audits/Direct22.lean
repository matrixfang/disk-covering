import DiskCovering.N22.Statement
import Lean

/-! Run in a fresh process. The combined library also contains search certificates
for other disk counts, so its full import list would be inappropriate here. -/
open Lean

run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    let path := m.toString
    if path.startsWith "DiskCovering.N22." then
      let leaf := (path.splitOn ".").getLast!
      if path.contains ".Tables." ||
         ["Tree", "Forest", "Project22", "Canonical22", "Screen22", "After13",
          "After14", "Book", "Decode", "Sieve", "Trail"].any (leaf.startsWith ·) then
        throwError "Unexpected n=22 search module {m}"
    if path.startsWith "DiskCovering.N21." then
      unless [`DiskCovering.N21.Classification.Bridge21, `DiskCovering.N21.Classification.Capacity,
              `DiskCovering.N21.Classification.Debt21, `DiskCovering.N21.Classification.Origin21,
              `DiskCovering.N21.Classification.Radial21, `DiskCovering.N21.Classification.Rim21,
              `DiskCovering.N21.Classification.Start21, `DiskCovering.N21.Classification.Windows21].contains m do
        throwError "Unexpected n=21 dependency {m}"
  -- Imported shared modules also contain search tools. Check which declarations
  -- the proofs use, including private auxiliaries, recursively through types and values.
  let restricted := [`DiskCovering.Combinatorics.Enumerate, `DiskCovering.Reduction.BranchPrune,
    `DiskCovering.Reduction.PrunedSafe, `DiskCovering.Reduction.Improvement,
    `DiskCovering.Reduction.PrunedGenerate, `DiskCovering.Reduction.SpanGenerate,
    `DiskCovering.N21.Classification.Start21]
  let allowed := [`DiskCover.Plantri.Enum.instDecidableEdge,
    `DiskCover.Plantri.FixedRim.Pack, `DiskCover.Plantri.FeasibleBelow]
  let mut pending := [``DiskCovering.N22.unique, ``DiskCovering.N22.congruent,
    ``DiskCovering.N22.exact, ``DiskCovering.N22.global, ``DiskCovering.N22.grid_minimum,
    ``DiskCover.TwentyTwo.explicit22]
  let mut seen : NameSet := {}
  let mut mods : NameSet := {}
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    if m.getRoot != `DiskCovering then continue
    seen := seen.insert n
    mods := mods.insert m
    if restricted.contains m && !allowed.any (·.isPrefixOf n) then
      throwError "Unexpected search dependency {m} -> {n}"
    let some decl := env.find? n | throwError "Missing {n}"
    for k in decl.getUsedConstantsAsSet do
      pending := k :: pending
  for n in [``DiskCover.TwentyTwo.Direct.geometric15, ``DiskCover.TwentyTwo.Direct.geometric13,
            ``DiskCover.TwentyTwo.Direct.geometric14, ``DiskCover.TwentyTwo.Stress.rigid] do
    unless seen.contains n do throwError "Missing direct proof dependency {n}"
  logInfo m!"Direct n=22 audit passed: {seen.size} declarations in {mods.size} project modules"
