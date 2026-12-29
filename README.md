# WOWII Conjecture 189: Split Graphs (Lean 4)

Standalone zero-Mathlib Lean 4 (`v4.37.1`, `import Init` only) formalization proving that **no connected split graph `G = (S, I)` with clique `S` (`|S| = k >= 1`) and independent set `I` (`|I| = m >= k + 2`) is a counterexample to Written on the Wall II Conjecture 189**.

## Statement

WOWII Conjecture 189 asks whether every finite simple connected graph `G` with `n > 1` satisfying

```
max_v distEven(v) <= 1 + sigma(G)
```

admits a Hamiltonian path, where `distEven(v)` counts vertices at even distance from `v` (including `v` itself at distance 0) and `sigma(G)` is the second-smallest degree of `G`.

## Result

In a connected split graph `G = (S, I)` with clique `S` (`|S| = k >= 1`) and independent set `I` (`|I| = m >= k + 2`), every vertex `v in I` has:
- itself at distance 0,
- every non-neighbor `s in S \ N(v)` at distance 2 (since `S` is a clique and `G` is connected),
- every `w in I \ {v}` sharing a common neighbor in `S` with `v` at distance 2.

These vertices are pairwise distinct, yielding the certified lower bound `distEvenLB k m adj v <= distEven(v)`. `Wowii189Split.wowii189_split_no_counterexample` proves that for any `sigma <= degI v1` (where `v1` is the second-smallest-degree vertex in `I`, so `sigma(G) <= degI v1`), there exists `v in I` with `1 + sigma < distEvenLB k m adj v`.

This complements the split-graph result for WOWII Conjecture 199 noted in `google-deepmind/formal-conjectures#8744`. The full WOWII Conjecture 189 remains open.

## Proof outline

Let `d1 = degI v1` (`1 <= d1 <= k`):
- **Case A (`d1 = k`):** `v1` is adjacent to all of `S`, so every `w in I \ {v1}` overlaps `v1`, giving `distEvenLB v1 >= 1 + (m - 1) >= k + 2 > 1 + d1`.
- **Case B (`k < 2 * d1 < 2 * k`):** By pigeonhole, every `w in I \ {v0, v1}` overlaps `v1`, giving `distEvenLB v1 >= 1 + (k - d1) + (m - 2) >= 2k + 1 - d1 > 1 + d1`.
- **Case C (`2 * d1 <= k`):** If `v1` overlaps any `w != v1`, or if `2 * d1 < k`, then `distEvenLB v1 > 1 + d1` immediately. Otherwise `2 * d1 = k` (`m >= 4`) and all vertices in `I \ {v1}` lie inside `S \ N(v1)` (size `d1`). Picking distinct `v2, v3 in I \ {v0, v1}`, `v2` fills `S \ N(v1)` and overlaps `v3`, giving `distEvenLB v2 >= 1 + d1 + 1 > 1 + d1`.

## Verification

Tested with Lean `v4.37.1` (`import Init` only, zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms):

```sh
lean -DautoImplicit=false Wowii189Split.lean
sha256sum -c SHA256SUMS.txt
```

`#print axioms Wowii189Split.wowii189_split_no_counterexample` reports only `[propext, Classical.choice, Quot.sound]`.

Note: One benign unused-variable warning (`hv` on line 170) is present in the archived file (`a22ba40c4a22b91123d3a7b4374bb299d1bbc07ce6327981b9ad1349b7a3f08f`).

## Contents

- `Wowii189Split.lean`: Standalone Lean 4 proof (410 lines).
- `SHA256SUMS.txt`: Checksums for all files.
- `LICENSE`: MIT license.

## Author

Jarett Dunn (@staccoverflow)
