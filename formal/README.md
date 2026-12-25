# Lean lemmas for the analytic estimates

`AnalyticLemmas.lean` proves the pointwise, finite and algebraic steps used in displays (1), (2) and (6) of the paper. They include:

- the weighted Bonferroni and fair-coin inequalities;
- the local density 2p − 1 at a split prime;
- the parametrisation of equal-norm pairs;
- the exponential-moment and tail constants;
- the dither kernel bounds;
- the closed form of the main term (8).

The asymptotic assembly is not formalized. It is written out in [the verification guide](../VERIFICATION-GUIDE-h9c3f2.md), which maps each theorem to its use.

The pinned versions are Lean 4.36.0 and Mathlib `v4.36.0` (commit `fc4f59e`).

```bash
lake exe cache get
lake build
```

The file was checked with `lean -DwarningAsError=true` against a prebuilt Mathlib tree at that commit. All 22 theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker --fresh` passed.
