# WOWII Conjecture 189: Complete Proof for Split Graphs (Lean 4)

Standalone zero-Mathlib Lean 4 (`v4.37.1`, `import Init` only) formalization proving that **no connected split graph `G = (S, I)` on `n >= 2` vertices is a counterexample to Written on the Wall II Conjecture 189**.

## Statement

WOWII Conjecture 189 asks whether every finite simple connected graph `G` with `n > 1` satisfying

```
max_v distEven(v) <= 1 + sigma(G)
```

admits a Hamiltonian path, where `distEven(v)` counts vertices at even distance from `v` (including `v` itself at distance 0) and `sigma(G)` is the second-smallest degree of `G`.

## Results

1. **Diameter `<= 2` (prior work):** Already settled by Ore's theorem for paths (`conjecture189.variants.ediam_le_two`).
2. **Diameter `= 3` (`Wowii189SplitComplete.lean`, ALL `k >= 1`, ALL `m >= 2`):**
   Every connected split graph `G = (S, I)` has diameter at most `3`, and `diam(G) = 3` iff there exist `u != v` in `I` with disjoint neighborhoods in `S`.
   - `wowii189_split_diam3_classification`: Under `max_{x in I} distEvenLB(x) <= 1 + sigma` (with at most one vertex of `I` having degree `< sigma`, which holds for `sigma(G)`), either:
     - `m = 2`, OR
     - `m >= 3` and there exists `v0 in I` such that `N(w) = S \ N(v0)` for every `w in I \ {v0}` and `m - 1 <= |S \ N(v0)|`.
   - `wowii189_split_diam3_has_ham_path`: Under the exact same hypotheses, `G` admits an explicit duplicate-free Hamiltonian path `p : List (Sum Nat Nat)`:
     - `m = 2`: `0 - s0 - (S \ {s0, s1}) - s1 - 1` (for `s0 in N(0)`, `s1 in N(1)`).
     - `m >= 3`: `[v0] ++ N(v0) ++ interleaveS (S \ N(v0)) (I \ {v0})`.
3. **Special case `|I| >= |S| + 2` (`Wowii189Split.lean`):**
   `wowii189_split_no_counterexample` directly proves that no connected split graph with `|I| >= |S| + 2` even satisfies the hypothesis `max_v distEven(v) <= 1 + sigma(G)`.

This complements the split-graph result for WOWII Conjecture 199 noted in `google-deepmind/formal-conjectures#8744`. The full WOWII Conjecture 189 (for non-split graphs) remains open.

## Verification

Tested with Lean `v4.37.1` (`import Init` only, zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms):

```sh
lean -DautoImplicit=false Wowii189SplitComplete.lean
lean -DautoImplicit=false Wowii189Split.lean
sha256sum -c SHA256SUMS.txt
```

`#print axioms` reports only `[propext, Classical.choice, Quot.sound]` for:
- `Wowii189SplitComplete.wowii189_split_diam3_classification` (0 errors, 0 warnings)
- `Wowii189SplitComplete.wowii189_split_diam3_has_ham_path` (0 errors, 0 warnings)
- `Wowii189Split.wowii189_split_no_counterexample` (0 errors, 1 benign unused-var warning `hv` on line 170)

## Contents

- `Wowii189SplitComplete.lean`: Complete diameter-3 classification and explicit Hamiltonian path proof (830 lines).
- `Wowii189Split.lean`: Earlier standalone proof for `|I| >= |S| + 2` (410 lines, preserved unchanged).
- `SHA256SUMS.txt`: Checksums for all files.
- `LICENSE`: MIT license.

## Author

Jarett Dunn (@staccoverflow)
