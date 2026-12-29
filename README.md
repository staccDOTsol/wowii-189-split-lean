> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# WOWII Conjecture 189: Complete Proofs for Split, Co-Bipartite, and Cut-Vertex Graphs (Lean 4)

Standalone zero-Mathlib Lean 4 (`v4.37.1`, `import Init` only) formalizations for Written on the Wall II Conjecture 189:

```
max_v distEven(v) <= 1 + sigma(G)  ==>  G has a Hamiltonian path
```

where `distEven(v)` counts vertices at even distance from `v` (including `v` itself at distance 0) and `sigma(G)` is the second-smallest degree of `G`.

## Results

1. **All connected split graphs (`Wowii189SplitComplete.lean`, `|S| = k >= 1`, `|I| = m >= 2`):**
   - Diameter `<= 2` is already settled by Ore's theorem for paths (`conjecture189.variants.ediam_le_two`).
   - Diameter `= 3` (`wowii189_split_diam3_classification` + `wowii189_split_diam3_has_ham_path`): under the hypothesis, either `m = 2`, or `m >= 3` with a unique `v0 in I` such that `N(w) = S \ N(v0)` for all `w in I \ {v0}` and `m - 1 <= |S \ N(v0)|`. Both cases yield an explicit duplicate-free Hamiltonian path.
   - Special case `|I| >= |S| + 2` (`Wowii189Split.lean`): directly ruled out as failing the hypothesis.
2. **All connected graphs with a cut-vertex separating `c >= 3` components (`Wowii189CutVertex.lean`):**
   - `wowii189_cutvertex_ge3_no_counterexample`: no finite simple connected graph with a cut-vertex `s` leaving `c >= 3` connected components satisfies `max_v distEven(v) <= 1 + sigma(G)`.
3. **Reduction for `c = 2` cut-vertex graphs (`Wowii189Cut2.lean`):**
   - `wowii189_c2_reduction`: for any `c = 2` graph `G = C1 u {s} u C2` satisfying `max_v distEven(v) <= 1 + sigma(G)`, proves `m1 <= 2 * sigma`, `m2 <= 2 * sigma`, `m1 + m2 <= 3 * sigma`, placing the smaller component strictly inside Dirac's regime (`m1 <= 2 * (sigma - 1)` for `sigma >= 4`) and the larger component inside Ore's regime except for the 2-value band `m2 in {2 * sigma - 1, 2 * sigma}` (at `m2 = 2 * sigma`, necessarily `odd2 = even2 = sigma` and `even1 = 0`).
4. **All connected co-bipartite graphs (`Wowii189CoBipartite.lean`):**
   - `cobipartite_has_ham_path`: every connected co-bipartite graph `(A, B)` with `|A| = a >= 1`, `|B| = b >= 1`, and a crossing edge `(a0, b0)` admits an explicit duplicate-free Hamiltonian path `((A \ {a0}) ++ [a0]) ++ ([b0] ++ (B \ {b0}))` unconditionally.
5. **All unbalanced graphs with `|I| >= |B| + 2` and `2 * sigma(G) > |B|` (`Wowii189Alpha.lean`, arbitrary non-clique `B`):**
   - `wowii189_alpha_high_sigma_no_cex`: for any finite simple connected graph with vertex partition `V = I u B` (`I` nodup independent set, `|I| >= |B| + 2`), `2 * sigma(G) > |B|`, and no assumption on `G[B]` or `diam(G)`, proves there exists `u in I` with `commonEvenCount G I B u > 1 + sigma(G)`. Note: the bridge from `commonEvenCount` to `distEven` (and `degIn` to full `deg_G`) applies when `B` is nodup and `I` is independent.
6. **WOWII Conjecture 199: minimum vertex cuts separating `c >= k + 2` arbitrary components (`Wowii199MinCut.lean`):**
   - `wowii199_mincut_no_cex`: for any `k`, any `c >= k + 2`, any cut vertex `s` outside components `0..c-1` adjacent to at least one vertex in each component `i < c`, and pairwise non-adjacency between distinct components `i, j < c`, constructs an explicit `Nodup` induced star `K_{1, c}` (`IsInducedStar G s reps`) of size `c + 1 >= k + 3 > 2 + k`, with kernel-verified non-vacuity witness `star4_witness` (`K_{1,3}`, `n=4, k=1, c=3`).

The full WOWII Conjectures 189 and 199 remain open.

## Verification

Tested with Lean `v4.37.1` (`import Init` only, zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms):

```sh
lean -DautoImplicit=false Wowii189SplitComplete.lean
lean -DautoImplicit=false Wowii189CutVertex.lean
lean -DautoImplicit=false Wowii189Cut2.lean
lean -DautoImplicit=false Wowii189CoBipartite.lean
lean -DautoImplicit=false Wowii189Alpha.lean
lean -DautoImplicit=false Wowii199MinCut.lean
lean -DautoImplicit=false Wowii189Split.lean
sha256sum -c SHA256SUMS.txt
```

`#print axioms` reports strictly `[propext, Classical.choice, Quot.sound]` for:
- `Wowii189SplitComplete.wowii189_split_diam3_classification` (0 errors, 0 warnings)
- `Wowii189SplitComplete.wowii189_split_diam3_has_ham_path` (0 errors, 0 warnings)
- `Wowii189CutVertex.wowii189_cutvertex_ge3_no_counterexample` (0 errors, 0 warnings)
- `Wowii189Cut2.wowii189_c2_reduction` (0 errors, 0 warnings)
- `Wowii189CoBipartite.cobipartite_has_ham_path` (0 errors, 0 warnings)
- `Wowii189Alpha.wowii189_alpha_high_sigma_no_cex` (0 errors, 0 warnings)
- `Wowii199MinCut.wowii199_mincut_no_cex` (0 errors, 0 warnings; `induced_star_leaf_unique_nbr` uses 0 axioms)
- `Wowii189Split.wowii189_split_no_counterexample` (0 errors, 1 benign unused-var warning `hv` on line 170)

## Contents

- `Wowii189SplitComplete.lean`: Complete diameter-3 split-graph classification and Hamiltonian path proof (830 lines).
- `Wowii189CutVertex.lean`: Exclusion of all cut-vertex graphs with `c >= 3` components (211 lines).
- `Wowii189Cut2.lean`: Exact layer-size reduction for `c = 2` cut-vertex graphs (60 lines).
- `Wowii189CoBipartite.lean`: Unconditional Hamiltonian path for all connected co-bipartite graphs (183 lines).
- `Wowii189Alpha.lean`: Exclusion of unbalanced graphs with `|I| >= |B| + 2`, `2 * sigma(G) > |B|`, and arbitrary non-clique `B` (274 lines).
- `Wowii199MinCut.lean`: WOWII Conjecture 199 induced-star `K_{1, c}` exclusion for minimum cuts separating `c >= k + 2` arbitrary components (185 lines).
- `Wowii189Split.lean`: Earlier standalone proof for `|I| >= |S| + 2` (410 lines, preserved unchanged).
- `SHA256SUMS.txt`: Checksums for all files.
- `LICENSE`: MIT license.

## Author

Jarett Dunn (@staccoverflow)
