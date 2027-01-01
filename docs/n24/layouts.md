# All optimal layouts for 24 discs

`Cover24.optimalLayouts24` in [Global24.lean](../../N24Layouts/Global24.lean) describes every covering of the closed unit disc by 24 equal closed discs at the optimal radius r = √(solution 114) ≈ 0.24530165016852390995. The optimality of this radius is the existing result `DiskCovering.N24.global`.

```lean
theorem Cover24.optimalLayouts24 (z : Layout 24) :
    Covers z (solution 114) ↔ Normal (centers solution) z (solution 114)
```

## Meaning

Write s = r², let c = `centers solution` be the reference layout, and let J(x, y) = (−y, x). `Normal` says that there are a rotation about the origin, a permutation of the 24 indices and a point w such that, after applying both,

- the 23 centres with index i ≠ 19 equal cᵢ, and
- the centre with index 19 is w, with ‖w − V‖ ≤ r for each of five points V.

The five points come from the ordered index pairs (23,18), (18,14), (14,0), (0,20), (20,23). For a pair with reference centres u, v,

    V = (u + v)/2 + √(s/‖v − u‖² − 1/4) · J(v − u).

Indices start at 0. The theorem holds for every z : Fin 24 → ℝ × ℝ and assumes no symmetry, triangulation or closeness to the reference. [AuditGlobal.lean](../../N24Layouts/AuditGlobal.lean) checks the same statement with `Covers` and `Normal` written out.

This is a classification, not uniqueness of all 24 centres, because one centre can move. Reflections need no separate case: the reference network is mapped to itself by reversing its cyclic order.

## Proof outline

1. [Equality.lean](../../N24Layouts/Equality.lean) and [Frame.lean](../../N24Layouts/Frame.lean) use the corrected energy with non-strict rod bounds. Equality of the radius forces all 58 nodes of the frame to agree with the reference.
2. [Endpoint.lean](../../N24Layouts/Endpoint.lean) applies this when the target network occurs, for s ≤ `solution 114`. In the 15-disc branch, [End15.lean](../../N24Layouts/End15.lean) treats that case separately. Every other case is excluded by the existing certificates, which already work below `cutoff`.
3. [FixedStart.lean](../../N24Layouts/FixedStart.lean) keeps the given layout throughout the search instead of choosing a new one.
4. [Gap.lean](../../N24Layouts/Gap.lean), [Pentagon.lean](../../N24Layouts/Pentagon.lean) and [Replacement.lean](../../N24Layouts/Replacement.lean) prove the five-point condition for the remaining disc in both directions.
5. [GlobalFrame.lean](../../N24Layouts/GlobalFrame.lean) combines these steps. [Global24.lean](../../N24Layouts/Global24.lean) inserts the four search roots and three pattern lists of the original proof.

## Verification

The files live outside `N24` because `scripts/verify24.py` fixes the digest and the import closure of that directory. Run from the repository root:

```sh
lake exe cache get
python3 -B N24Layouts/audit.py .
python3 -B N24Layouts/replay.py . --jobs 4
python3 -B N24Layouts/post.py .
```

`replay.py` first runs `scripts/verify24.py` and then builds the 17 additional modules. `post.py` runs `leanchecker` on `Global24`, checks the written-out statement and audits the kernel dependencies. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.
