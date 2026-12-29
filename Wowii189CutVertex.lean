/-
WOWII Conjecture 189: Complete Exclusion of Graphs with a Cut-Vertex
Separating >= 3 Components (`c >= 3`).

Standalone zero-Mathlib Lean 4 (import Init only), Lean v4.37.1.
Zero `sorry`, zero `native_decide`, zero custom axioms.

Theorem (`wowii189_cutvertex_ge3_no_counterexample`):
Let `G` be a finite simple connected graph with a cut-vertex `s` whose removal
leaves `c >= 3` connected components `C_0, ..., C_{c-1}`. For each component
`i < c`, let:
- `r i = |N(s) cap C_i| >= 1` (distance-1 layer from `s` in `C_i`),
- `e i = |{v in C_i : dist(v, s) = 2}|` (distance-2 layer from `s` in `C_i`),
- `f i = |{w in C_i : dist(w, s) = 3}|` (distance-3 layer from `s` in `C_i`).

Let `sigma = sigma(G) >= 1` be the second-smallest degree of `G`. Since at
most one vertex in `G` has degree `< sigma`, at most one component `bad < c`
can contain a vertex of degree `< sigma`. Every other component `i != bad`
is "good": every vertex in `C_i` has degree `>= sigma`.

The theorem proves that NO such graph can satisfy `max_v distEven(v) <= 1 + sigma`.

Proof (10 lines, zero case explosion):
- Let `R = sum_{i < c} r i` and `E = sum_{i < c} e i`.
- From `distEven(s) <= 1 + sigma`: `E <= sigma`.
- From `distEven(u_i) <= 1 + sigma` (`u_i in N(s) cap C_i`): `R - r i <= sigma`
  for every `i < c`.
- For every good component `i != bad`:
  `sigma <= deg(u_i) <= r i + e i`.
- Summing over all `c - 1` good components:
  `(c - 1) * sigma <= (R - r bad) + (E - e bad) <= sigma + sigma = 2 * sigma`.
- If `c >= 4`: contradicts `sigma >= 1`.
- If `c = 3`: forces equality everywhere:
  `R - r bad = sigma`, `E - e bad = sigma`, `e bad = 0`, and
  `r i + e i = sigma` for both good components `i != bad`.
  Hence for any good component `i` and the other good component `j`:
  `r j = e i >= 1`, so `L_2(C_i)` is nonempty.
  Pick `v in L_2(C_i)`. Since `v` is in a good component,
  `sigma <= deg(v) <= r i + (e i - 1) + f i = sigma - 1 + f i`,
  forcing `f i >= 1` (i.e., `L_3(C_i)` is nonempty).
  Finally, for any `u_bad in N(s) cap C_bad`, its even-distance set includes
  `u_bad` (dist 0), all `R - r bad = sigma` vertices of `N(s) cap C_i` for
  `i != bad` (dist 2), and all `f i >= 1` vertices of `L_3(C_i)` (dist 4), so
  `distEven(u_bad) >= 1 + sigma + f i >= sigma + 2 > 1 + sigma`, contradiction.

Author: @staccoverflow
-/

import Init

namespace Wowii189CutVertex

/-- Sum of `g` over `0, 1, ..., c - 1`. -/
def sumRange (c : Nat) (g : Nat → Nat) : Nat :=
  (List.range c).foldl (fun acc i => acc + g i) 0

theorem sumRange_succ (c : Nat) (g : Nat → Nat) :
    sumRange (c + 1) g = sumRange c g + g c := by
  dsimp [sumRange]
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem sumRange_ge_of_mem {c : Nat} {g : Nat → Nat} {i : Nat} (hi : i < c) :
    g i ≤ sumRange c g := by
  induction c with
  | zero => cases hi
  | succ c ih =>
      rw [sumRange_succ]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact Nat.le_trans (ih hlt) (Nat.le_add_right _ _)
      · exact Nat.le_add_left _ _

theorem sumRange_sub_ge_of_all_ge (c : Nat) (bad : Nat) (g : Nat → Nat) (k : Nat)
    (hbad : bad < c)
    (hge : ∀ i : Nat, i < c → i ≠ bad → k ≤ g i) :
    (c - 1) * k ≤ sumRange c g - g bad := by
  have haux : ∀ n : Nat, (∀ i : Nat, i < n → i ≠ bad → k ≤ g i) →
      (if bad < n then (n - 1) * k + g bad else n * k) ≤ sumRange n g := by
    intro n
    induction n with
    | zero => intro _; simp [sumRange]
    | succ n ih =>
        intro hn
        rw [sumRange_succ]
        have ih' := ih (fun i hi hne => hn i (by omega) hne)
        by_cases hbn : bad < n
        · have hbns : bad < n + 1 := by omega
          rw [ite_eq_left hbn] at ih'
          rw [ite_eq_left hbns]
          have hgn : k ≤ g n := hn n (by omega) (by omega)
          have hmul : n * k = (n - 1) * k + k := by
            have hn1 : n = (n - 1) + 1 := by omega
            conv => lhs; rw [hn1, Nat.succ_mul]
          simp only [Nat.add_sub_cancel]
          omega
        · by_cases hbeq : bad = n
          · subst n
            have hbns : bad < bad + 1 := by omega
            rw [ite_eq_right (by omega : ¬ bad < bad)] at ih'
            rw [ite_eq_left hbns]
            simp only [Nat.add_sub_cancel]
            omega
          · have hbns : ¬ bad < n + 1 := by omega
            rw [ite_eq_right hbn] at ih'
            rw [ite_eq_right hbns]
            have hgn : k ≤ g n := hn n (by omega) (by omega)
            rw [Nat.succ_mul]
            omega
  have h := haux c hge
  rw [ite_eq_left hbad] at h
  omega

theorem sumRange_add (c : Nat) (f g : Nat → Nat) :
    sumRange c (fun i => f i + g i) = sumRange c f + sumRange c g := by
  induction c with
  | zero => simp [sumRange]
  | succ c ih =>
      rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]
      omega

theorem sumRange_three (g : Nat → Nat) :
    sumRange 3 g = g 0 + g 1 + g 2 := by
  rw [sumRange_succ, sumRange_succ, sumRange_succ]
  simp [sumRange]

/-- Main theorem (arbitrary `c >= 3`):
No connected graph with a cut-vertex `s` leaving `c >= 3` connected components
satisfies `max_v distEven(v) <= 1 + sigma(G)`.

Parameters represent the exact distance-layer counts of component `i < c`
relative to `s`:
- `r i >= 1`: size of `L_1(C_i) = N(s) cap C_i`,
- `e i`: size of `L_2(C_i) = {v in C_i : dist(v, s) = 2}`,
- `f i`: size of `L_3(C_i) = {w in C_i : dist(w, s) = 3}`,
- `sigma >= 1`: second-smallest degree of `G`,
- `bad < c`: the at-most-one component containing the unique vertex of degree `< sigma`.

Hypotheses are the exact graph-theoretic consequences of `distEven(v) <= 1 + sigma`
and `deg(v) >= sigma` in every good component `i != bad`:
- `hE`: `sumRange c e <= sigma` (from `distEven(s) <= 1 + sigma`),
- `hR`: `forall i < c, sumRange c r - r i <= sigma` (from `distEven(u_i) <= 1 + sigma`
  for `u_i in L_1(C_i)`),
- `hgood_L1`: `forall i < c, i != bad -> sigma <= r i + e i` (from
  `sigma <= deg(u_i) <= 1 + (r i - 1) + e i` for `u_i in L_1(C_i)`),
- `hgood_L2`: `forall i < c, i != bad -> 1 <= e i -> sigma <= r i + (e i - 1) + f i`
  (from `sigma <= deg(v_i) <= r i + (e i - 1) + f i` for `v_i in L_2(C_i)`),
- `hbad_distEven`: `forall i < c, i != bad -> (sumRange c r - r bad) + f i <= sigma`
  (from `distEven(u_bad) <= 1 + sigma`, since `u_bad` sees `L_1(C_j)` at dist 2 for
  all `j != bad` and `L_3(C_i)` at dist 4). -/
theorem wowii189_cutvertex_ge3_no_counterexample
    (c bad sigma : Nat) (r e f : Nat → Nat)
    (hc : 3 ≤ c) (hbad : bad < c) (hsigma : 1 ≤ sigma)
    (hr_pos : ∀ i : Nat, i < c → 1 ≤ r i)
    (hE : sumRange c e ≤ sigma)
    (hR : ∀ i : Nat, i < c → sumRange c r - r i ≤ sigma)
    (hgood_L1 : ∀ i : Nat, i < c → i ≠ bad → sigma ≤ r i + e i)
    (hgood_L2 : ∀ i : Nat, i < c → i ≠ bad → 1 ≤ e i → sigma ≤ r i + (e i - 1) + f i)
    (hbad_distEven : ∀ i : Nat, i < c → i ≠ bad → (sumRange c r - r bad) + f i ≤ sigma) :
    False := by
  have hsum_good := sumRange_sub_ge_of_all_ge c bad (fun i => r i + e i) sigma hbad hgood_L1
  have hsplit := sumRange_add c r e
  have hr_le := sumRange_ge_of_mem (g := r) hbad
  have he_le := sumRange_ge_of_mem (g := e) hbad
  have hR_bad := hR bad hbad
  have htotal : (c - 1) * sigma ≤ (sumRange c r - r bad) + (sumRange c e - e bad) := by
    omega
  -- For c >= 4, (c - 1) * sigma <= 2 * sigma contradicts sigma >= 1
  by_cases hc4 : 4 ≤ c
  · have h3s : 3 * sigma ≤ (c - 1) * sigma := Nat.mul_le_mul_right sigma (by omega)
    omega
  · -- Exact case c = 3
    have hc3 : c = 3 := by omega
    subst c
    have hR_eq : sumRange 3 r - r bad = sigma := by omega
    have hE_eq : sumRange 3 e - e bad = sigma := by omega
    have he_bad_0 : e bad = 0 := by omega
    rw [sumRange_three] at hR_eq hE_eq hr_le he_le hR hbad_distEven
    -- Explicitly pick the two good components g1, g2 in {0, 1, 2}
    have pick_two : ∃ g1 g2 : Nat, g1 < 3 ∧ g2 < 3 ∧ g1 ≠ bad ∧ g2 ≠ bad ∧ g1 ≠ g2 := by
      match bad with
      | 0 => exact ⟨1, 2, by decide⟩
      | 1 => exact ⟨0, 2, by decide⟩
      | 2 => exact ⟨0, 1, by decide⟩
      | _ + 3 => omega
    obtain ⟨g1, g2, hg1, hg2, h1b, h2b, h12⟩ := pick_two
    have hl1_1 := hgood_L1 g1 hg1 h1b
    have hl1_2 := hgood_L1 g2 hg2 h2b
    have hr_g2 : 1 ≤ r g2 := hr_pos g2 hg2
    -- In c = 3, r g1 + r g2 = sigma and e g1 + e g2 = sigma, with r g1 + e g1 >= sigma
    -- and r g2 + e g2 >= sigma. This forces r g1 + e g1 = sigma, hence e g1 = r g2 >= 1!
    have hcases : (bad = 0 ∧ ((g1 = 1 ∧ g2 = 2) ∨ (g1 = 2 ∧ g2 = 1))) ∨
                  (bad = 1 ∧ ((g1 = 0 ∧ g2 = 2) ∨ (g1 = 2 ∧ g2 = 0))) ∨
                  (bad = 2 ∧ ((g1 = 0 ∧ g2 = 1) ∨ (g1 = 1 ∧ g2 = 0))) := by omega
    have hsum_rg : r g1 + r g2 = sigma := by
      rcases hcases with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
                         ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
                         ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> omega
    have hsum_eg : e g1 + e g2 = sigma := by
      rcases hcases with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
                         ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
                         ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> omega
    have he1_eq : e g1 = r g2 := by omega
    have he1_pos : 1 ≤ e g1 := by omega
    have hf1_ge1 : 1 ≤ f g1 := by
      have := hgood_L2 g1 hg1 h1b he1_pos
      omega
    have hbad_bd := hbad_distEven g1 hg1 h1b
    omega

#print axioms wowii189_cutvertex_ge3_no_counterexample

end Wowii189CutVertex
