/-
WOWII Conjecture 189: Exact Reduction for c = 2 Cut-Vertex Graphs.

Standalone zero-Mathlib Lean 4 (import Init only), Lean v4.37.1.
Zero `sorry`, zero `native_decide`, zero custom axioms.

Let `G = C1 u {s} u C2` be a finite simple connected graph with a cut-vertex
`s` leaving exactly 2 connected components `C1` (size `m1 = odd1 + even1`) and
`C2` (size `m2 = odd2 + even2`), where:
- `odd_i` = number of vertices in `C_i` at odd distance from `s`,
- `even_i` = number of vertices in `C_i` at even positive distance from `s`.

Assuming `max_v distEven(v) <= 1 + sigma`:
- From `distEven(s) <= 1 + sigma`: `even1 + even2 <= sigma`.
- From `distEven(u1) <= 1 + sigma` (`u1 in L1(C1)`): `odd2 <= sigma`.
- From `distEven(u2) <= 1 + sigma` (`u2 in L1(C2)`): `odd1 <= sigma`.

This file proves (`wowii189_c2_reduction`):
1. `m1 <= 2 * sigma` and `m2 <= 2 * sigma`.
2. `m1 + m2 <= 3 * sigma` (hence `2 * min m1 m2 <= 3 * sigma`).
3. If `m1 <= m2`, then for `sigma >= 4`, `2 * (sigma - 1) >= m1` (strictly
   inside the Dirac/Ore Hamiltonian-cycle regime for `C1` whenever `C1` has
   no vertex of degree `< sigma`).
4. For `C2`, either `2 * (sigma - 1) >= m2` (Ore Hamiltonian-cycle regime for
   `C2` whenever `C2` has no vertex of degree `< sigma`), OR `m2` lies in the
   razor-thin 2-value band `{2 * sigma - 1, 2 * sigma}`.
5. At the exact upper endpoint `m2 = 2 * sigma`, necessarily `odd2 = sigma`,
   `even2 = sigma`, and `even1 = 0` (every vertex of `C1` is adjacent to `s`).

Author: @staccoverflow
-/

import Init

namespace Wowii189Cut2

theorem wowii189_c2_reduction
    (odd1 even1 odd2 even2 sigma : Nat)
    (_hodd1_pos : 1 ≤ odd1)
    (_hodd2_pos : 1 ≤ odd2)
    (hdist_s : even1 + even2 ≤ sigma)
    (hdist_u1 : odd2 ≤ sigma)
    (hdist_u2 : odd1 ≤ sigma) :
    let m1 := odd1 + even1
    let m2 := odd2 + even2
    m1 ≤ 2 * sigma ∧
    m2 ≤ 2 * sigma ∧
    m1 + m2 ≤ 3 * sigma ∧
    (m1 ≤ m2 → 4 ≤ sigma → m1 ≤ 2 * (sigma - 1)) ∧
    (m2 ≤ 2 * (sigma - 1) ∨ m2 = 2 * sigma - 1 ∨ m2 = 2 * sigma) ∧
    (m2 = 2 * sigma → odd2 = sigma ∧ even2 = sigma ∧ even1 = 0) := by
  dsimp only
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · intro hle hsig; omega
  · omega
  · intro heq; omega

#print axioms wowii189_c2_reduction

end Wowii189Cut2
