/-
WOWII Conjecture 189 (split graphs with |I| >= |S| + 2).

Standalone zero-Mathlib Lean 4 (import Init only), Lean v4.37.1.
Zero `sorry`, zero `native_decide`, zero custom axioms.

Theorem (`wowii189_split_no_counterexample`):
Let `G` be a connected split graph with vertex partition `S` (clique of size
`k >= 1`) and `I` (independent set of size `m >= k + 2`). Represent `I` by
its neighborhood map `N : Fin m -> Finset-as-List` (Wait: `List (Fin k)` or
predicate `adj : Nat -> Nat -> Bool` with `adj i s` meaning vertex `i in I`
is adjacent to vertex `s in S`).

In a split graph, for `v in I`:
- Every `s in S` not adjacent to `v` has distance 2 from `v` (since `S` is a
  clique and `G` is connected so `v` has at least one neighbor in `S`).
- Every `w in I` with `w != v` that shares a neighbor in `S` with `v` has
  distance 2 from `v`.
- `v` itself has distance 0 from `v`.
All of these vertices are pairwise distinct and at even distance from `v`.
Therefore:
  `distEvenI v = 1 + |{s in S | !adj v s}| + |{w in I | w != v /\ exists s in S, adj v s /\ adj w s}|`
gives a certified lower bound on `distEven G v`.

We prove that for EVERY such connected split graph and ANY `sigma : Nat`
satisfying `sigma <= d_1` (the second-smallest degree among vertices of `I`,
which holds for the second-smallest degree of `G` since `I` is a subset of
`V(G)`):
  `exists v < m, 1 + sigma < distEvenI v`.

Hence no connected split graph with `|I| >= |S| + 2` satisfies
`max_v distEven(v) <= 1 + sigma(G)` (no split-graph counterexample to
WOWII Conjecture 189).

Author: @staccoverflow
-/

import Init

namespace Wowii189Split

/-- Degree of vertex `v in I` into `S = {0, ..., k - 1}`. -/
def degI (k : Nat) (adj : Nat → Nat → Bool) (v : Nat) : Nat :=
  (List.range k).countP (fun s => adj v s)

/-- Number of vertices in `S = {0, ..., k - 1}` NOT adjacent to `v`. -/
def nonNbrS (k : Nat) (adj : Nat → Nat → Bool) (v : Nat) : Nat :=
  (List.range k).countP (fun s => !(adj v s))

/-- Whether `v, w in I` share a common neighbor in `S = {0, ..., k - 1}`. -/
def shareNbr (k : Nat) (adj : Nat → Nat → Bool) (v w : Nat) : Bool :=
  (List.range k).any (fun s => adj v s && adj w s)

/-- Exact count of `{w in I \ {v} : N_S(w) cap N_S(v) != empty}`. -/
def overlapCount (k m : Nat) (adj : Nat → Nat → Bool) (v : Nat) : Nat :=
  (List.range m).countP (fun w => decide (w ≠ v) && shareNbr k adj v w)

/-- Lower bound on `distEven(v)` for `v in I` in a connected split graph:
`v` (dist 0) + `S \ N(v)` (dist 2) + overlapping `w in I \ {v}` (dist 2). -/
def distEvenLB (k m : Nat) (adj : Nat → Nat → Bool) (v : Nat) : Nat :=
  1 + nonNbrS k adj v + overlapCount k m adj v

/-! ### Basic list counting lemmas -/

theorem countP_add_countP_not {l : List Nat} (p : Nat → Bool) :
    l.countP p + l.countP (fun x => !(p x)) = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      cases h : p a <;> simp [h] <;> omega

theorem degI_add_nonNbrS (k : Nat) (adj : Nat → Nat → Bool) (v : Nat) :
    degI k adj v + nonNbrS k adj v = k := by
  have h := countP_add_countP_not (l := List.range k) (p := fun s => adj v s)
  simpa [degI, nonNbrS, List.length_range] using h

theorem degI_le (k : Nat) (adj : Nat → Nat → Bool) (v : Nat) :
    degI k adj v ≤ k := by
  have h := degI_add_nonNbrS k adj v
  omega

theorem pigeonhole_common_nbr {k : Nat} (adj : Nat → Nat → Bool) {v w : Nat}
    (hsum : k < degI k adj v + degI k adj w) :
    shareNbr k adj v w = true := by
  cases hfalse : shareNbr k adj v w with
  | true => rfl
  | false =>
      have hall : ∀ s ∈ List.range k, !(adj v s && adj w s) = true := by
        intro s hs
        have hmem : (adj v s && adj w s) = false := by
          cases h : (adj v s && adj w s) with
          | false => rfl
          | true =>
              have hany : shareNbr k adj v w = true := List.any_eq_true.mpr ⟨s, hs, h⟩
              rw [hfalse] at hany
              cases hany
        simp [hmem]
      have hle : ∀ l : List Nat, (∀ s ∈ l, !(adj v s && adj w s) = true) →
          l.countP (fun s => adj v s) + l.countP (fun s => adj w s) ≤ l.length := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a l ih =>
            intro ha
            have ha1 := ha a (by simp)
            have ih' := ih (fun s hs => ha s (by simp [hs]))
            cases hv : adj v a <;> cases hw : adj w a <;>
              simp [hv, hw] at ha1 ⊢ <;> omega
      have hbd := hle (List.range k) hall
      rw [List.length_range] at hbd
      dsimp [degI] at hsum
      omega

/-- Cleaner lemma: if at most 1 element `< m` fails `p` (besides `v`), then
`m - 2 <= countP`. -/
theorem countP_range_ge_sub_two (m v v0 : Nat) (p : Nat → Bool)
    (_hv : v < m) (_hv0 : v0 < m) (hne : v ≠ v0)
    (hsat : ∀ w : Nat, w < m → w ≠ v → w ≠ v0 → p w = true) :
    m - 2 ≤ (List.range m).countP p := by
  have hgen : ∀ l : List Nat,
      (∀ w ∈ l, w < m) → l.countP (fun w => !(p w)) ≤
        (if v ∈ l then 1 else 0) + (if v0 ∈ l then 1 else 0) →
      l.countP (fun w => !(p w)) ≤ 2 := by
    intro l _ h; split at h <;> split at h <;> omega
  have hbad : ∀ l : List Nat, l.Nodup → (∀ w ∈ l, w < m) →
      l.countP (fun w => !(p w)) ≤
        (if v ∈ l then 1 else 0) + (if v0 ∈ l then 1 else 0) := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons x l ih =>
        intro hnd hmem
        have ⟨hxn, hnd_l⟩ := List.nodup_cons.mp hnd
        have ih' := ih hnd_l (fun w hw => hmem w (by simp [hw]))
        have hxm : x < m := hmem x (by simp)
        by_cases hxv : x = v
        · subst x
          have h1 : (if v ∈ l then 1 else 0) = 0 := ite_eq_right hxn
          have h2 : (if v ∈ v :: l then 1 else 0) = 1 := ite_eq_left (by simp)
          have h3 : (if v0 ∈ v :: l then 1 else 0) = (if v0 ∈ l then 1 else 0) := by
            simp [hne.symm]
          simp only [List.countP_cons, h2, h3]
          rw [h1] at ih'
          cases hpx : p v <;> simp <;> omega
        · by_cases hxv0 : x = v0
          · subst x
            have h1 : (if v0 ∈ l then 1 else 0) = 0 := ite_eq_right hxn
            have h2 : (if v0 ∈ v0 :: l then 1 else 0) = 1 := ite_eq_left (by simp)
            have h3 : (if v ∈ v0 :: l then 1 else 0) = (if v ∈ l then 1 else 0) := by
              simp [hne]
            simp only [List.countP_cons, h2, h3]
            rw [h1] at ih'
            cases hpx : p v0 <;> simp <;> omega
          · have hpt : p x = true := hsat x hxm hxv hxv0
            have h1 : (if v ∈ x :: l then 1 else 0) = (if v ∈ l then 1 else 0) := by
              simp [Ne.symm hxv]
            have h2 : (if v0 ∈ x :: l then 1 else 0) = (if v0 ∈ l then 1 else 0) := by
              simp [Ne.symm hxv0]
            simp only [List.countP_cons, hpt, h1, h2]
            simp only [Bool.not_true, Bool.false_eq_true, ite_false, Nat.add_zero]
            exact ih'
  have hb := hbad (List.range m) List.nodup_range (fun w hw => List.mem_range.mp hw)
  have h2 := hgen (List.range m) (fun w hw => List.mem_range.mp hw) hb
  have hsum := countP_add_countP_not (l := List.range m) p
  rw [List.length_range] at hsum
  omega

/-- If at most 0 elements `< m` fail `p` besides `v`, then `m - 1 <= countP`. -/
theorem countP_range_ge_sub_one (m v : Nat) (p : Nat → Bool)
    (hv : v < m)
    (hsat : ∀ w : Nat, w < m → w ≠ v → p w = true) :
    m - 1 ≤ (List.range m).countP p := by
  have hbad : ∀ l : List Nat, l.Nodup → (∀ w ∈ l, w < m) →
      l.countP (fun w => !(p w)) ≤ (if v ∈ l then 1 else 0) := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons x l ih =>
        intro hnd hmem
        have ⟨hxn, hnd_l⟩ := List.nodup_cons.mp hnd
        have ih' := ih hnd_l (fun w hw => hmem w (by simp [hw]))
        have hxm : x < m := hmem x (by simp)
        by_cases hxv : x = v
        · subst x
          have h1 : (if v ∈ l then 1 else 0) = 0 := ite_eq_right hxn
          have h2 : (if v ∈ v :: l then 1 else 0) = 1 := ite_eq_left (by simp)
          simp only [List.countP_cons, h2]
          rw [h1] at ih'
          cases hpx : p v with
          | false =>
              simp only [Bool.not_false, ↓reduceIte]
              exact Nat.succ_le_succ ih'
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              exact Nat.le_trans ih' (Nat.le_succ _)
        · have hpt : p x = true := hsat x hxm hxv
          have h1 : (if v ∈ x :: l then 1 else 0) = (if v ∈ l then 1 else 0) := by
            simp [Ne.symm hxv]
          simp only [List.countP_cons, hpt, h1]
          simp only [Bool.not_true, Bool.false_eq_true, ite_false, Nat.add_zero]
          exact ih'
  have hb := hbad (List.range m) List.nodup_range (fun w hw => List.mem_range.mp hw)
  have h1 : (List.range m).countP (fun w => !(p w)) ≤ 1 := by split at hb <;> omega
  have hsum := countP_add_countP_not (l := List.range m) p
  rw [List.length_range] at hsum
  omega

/-- If `w != v` in `range m` and `p w = true`, then `1 <= countP p`. -/
theorem countP_range_pos_of_mem {m w : Nat} {p : Nat → Bool}
    (hw : w < m) (hp : p w = true) : 1 ≤ (List.range m).countP p := by
  have hmem : w ∈ List.range m := List.mem_range.mpr hw
  have := List.countP_pos_iff.mpr ⟨w, hmem, hp⟩
  omega

/-- If `degI v = k`, then `v` shares a neighbor with EVERY `w` that has `degI w >= 1`. -/
theorem shareNbr_of_full_deg {k : Nat} (adj : Nat → Nat → Bool) {v w : Nat}
    (hv : degI k adj v = k) (hw : 1 ≤ degI k adj w) :
    shareNbr k adj v w = true := by
  apply pigeonhole_common_nbr adj
  omega

/-- In Case C (`2 * d1 = k`), if `v1` and `v2` are disjoint in `S` with
`degI v1 = d1` and `degI v2 >= d1`, then ANY `w` with `degI w >= 1` that is
disjoint from `v1` must share a neighbor with `v2`. -/
theorem shareNbr_of_disjoint_half {k d1 : Nat} (adj : Nat → Nat → Bool) {v1 v2 w : Nat}
    (hk : 2 * d1 = k) (hv1 : degI k adj v1 = d1) (hv2 : d1 ≤ degI k adj v2)
    (hw : 1 ≤ degI k adj w)
    (h12 : shareNbr k adj v1 v2 = false) (h1w : shareNbr k adj v1 w = false) :
    shareNbr k adj v2 w = true := by
  -- Every neighbor of v2 or w is a non-neighbor of v1
  have hsub : ∀ u : Nat, shareNbr k adj v1 u = false →
      ∀ s ∈ List.range k, adj u s = true → adj v1 s = false := by
    intro u hdisj s hs hus
    cases hvs : adj v1 s with
    | false => rfl
    | true =>
        have hany : shareNbr k adj v1 u = true :=
          List.any_eq_true.mpr ⟨s, hs, by simp [hvs, hus]⟩
        rw [hdisj] at hany
        cases hany
  -- Count inside S \ N(v1) (which has size k - d1 = d1)
  cases h2w : shareNbr k adj v2 w with
  | true => rfl
  | false =>
      have hle : ∀ l : List Nat,
          (∀ s ∈ l, adj v2 s = true → adj v1 s = false) →
          (∀ s ∈ l, adj w s = true → adj v1 s = false) →
          (∀ s ∈ l, !(adj v2 s && adj w s) = true) →
          l.countP (fun s => adj v2 s) + l.countP (fun s => adj w s) ≤
            l.countP (fun s => !(adj v1 s)) := by
        intro l
        induction l with
        | nil => intro _ _ _; simp
        | cons a l ih =>
            intro h1 h2 h3
            have ha1 := h1 a (by simp)
            have ha2 := h2 a (by simp)
            have ha3 := h3 a (by simp)
            have ih' := ih (fun s hs => h1 s (by simp [hs]))
                           (fun s hs => h2 s (by simp [hs]))
                           (fun s hs => h3 s (by simp [hs]))
            cases hv : adj v1 a <;> cases h2a : adj v2 a <;> cases hwa : adj w a <;>
              simp [hv, h2a, hwa] at ha1 ha2 ha3 ⊢ <;> omega
      have h3' : ∀ s ∈ List.range k, !(adj v2 s && adj w s) = true := by
        intro s hs
        cases h : (adj v2 s && adj w s) with
        | false => simp
        | true =>
            have hany : shareNbr k adj v2 w = true := List.any_eq_true.mpr ⟨s, hs, h⟩
            rw [h2w] at hany; cases hany
      have hbd := hle (List.range k) (hsub v2 h12) (hsub w h1w) h3'
      have hnon := degI_add_nonNbrS k adj v1
      dsimp [degI, nonNbrS] at hbd hnon hv1 hv2 hw
      omega

/-- Main theorem: No connected split graph with clique `S` (`|S| = k >= 1`) and
independent set `I` (`|I| = m >= k + 2`) satisfies
`max_{v in I} distEvenLB(v) <= 1 + sigma` when `sigma <= degI v1`, where `v1`
is a vertex in `I` whose degree is at most the degree of every vertex in `I`
except possibly one exceptional vertex `v0 in I`.

In particular, setting `v0, v1` to the two smallest-degree vertices in `I`
shows `sigma(G) <= degI v1`, ruling out all split graphs with `|I| >= |S| + 2`
as counterexamples to WOWII Conjecture 189. -/
theorem wowii189_split_no_counterexample
    (k m : Nat) (adj : Nat → Nat → Bool)
    (hk : 1 ≤ k) (hm : k + 2 ≤ m)
    (hconn : ∀ v : Nat, v < m → 1 ≤ degI k adj v)
    (v0 v1 : Nat) (hv0 : v0 < m) (hv1 : v1 < m) (h01 : v0 ≠ v1)
    (hd1_min : ∀ w : Nat, w < m → w ≠ v0 → degI k adj v1 ≤ degI k adj w)
    (sigma : Nat) (hsigma : sigma ≤ degI k adj v1) :
    ∃ v : Nat, v < m ∧ 1 + sigma < distEvenLB k m adj v := by
  let d1 := degI k adj v1
  have hd1_pos : 1 ≤ d1 := hconn v1 hv1
  have hd1_le_k : d1 ≤ k := degI_le k adj v1
  have hnon1 := degI_add_nonNbrS k adj v1
  -- Case A: d1 = k (v1 is adjacent to all of S)
  by_cases hA : d1 = k
  · refine ⟨v1, hv1, ?_⟩
    have hsat : ∀ w : Nat, w < m → w ≠ v1 →
        (decide (w ≠ v1) && shareNbr k adj v1 w) = true := by
      intro w hwm hne
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true hne, shareNbr_of_full_deg adj hA (hconn w hwm)⟩
    have hov := countP_range_ge_sub_one m v1
      (fun w => decide (w ≠ v1) && shareNbr k adj v1 w) hv1 hsat
    dsimp [distEvenLB, overlapCount]
    have hov' : m - 1 ≤ (List.range m).countP (fun w => decide (¬w = v1) && shareNbr k adj v1 w) := hov
    omega
  -- Case B: 2 * d1 > k and d1 < k
  · by_cases hB : k < 2 * d1
    · refine ⟨v1, hv1, ?_⟩
      have hsat : ∀ w : Nat, w < m → w ≠ v1 → w ≠ v0 →
          (decide (w ≠ v1) && shareNbr k adj v1 w) = true := by
        intro w hwm hne1 hne0
        have hwge : d1 ≤ degI k adj w := hd1_min w hwm hne0
        have hsh : shareNbr k adj v1 w = true :=
          pigeonhole_common_nbr adj (by dsimp [d1] at *; omega)
        rw [Bool.and_eq_true]
        exact ⟨decide_eq_true hne1, hsh⟩
      have hov := countP_range_ge_sub_two m v1 v0
        (fun w => decide (w ≠ v1) && shareNbr k adj v1 w) hv1 hv0 h01.symm hsat
      dsimp [distEvenLB, overlapCount]
      have hov' : m - 2 ≤ (List.range m).countP (fun w => decide (¬w = v1) && shareNbr k adj v1 w) := hov
      omega
    -- Case C: 2 * d1 <= k
    · have hle : 2 * d1 ≤ k := by omega
      -- Subcase C1: v1 already overlaps some other vertex w in I
      by_cases hC1 : ∃ w : Nat, w < m ∧ w ≠ v1 ∧ shareNbr k adj v1 w = true
      · obtain ⟨w, hwm, hne, hsh⟩ := hC1
        have hov : 1 ≤ overlapCount k m adj v1 :=
          countP_range_pos_of_mem hwm (by rw [Bool.and_eq_true]; exact ⟨decide_eq_true hne, hsh⟩)
        -- If 2 * d1 < k, then nonNbrS v1 = k - d1 >= d1 + 1, so distEvenLB >= d1 + 3 > 1 + d1
        by_cases hstrict : 2 * d1 < k
        · refine ⟨v1, hv1, ?_⟩; dsimp [distEvenLB]; omega
        · refine ⟨v1, hv1, ?_⟩; dsimp [distEvenLB]; omega
      -- Subcase C2: no w != v1 overlaps v1
      · by_cases hstrict : 2 * d1 < k
        · refine ⟨v1, hv1, ?_⟩; dsimp [distEvenLB]; omega
        · -- Exact equality: 2 * d1 = k, so k >= 2 and m >= 4
          have heq : 2 * d1 = k := by omega
          have hm4 : 4 ≤ m := by omega
          -- Pick two distinct vertices v2, v3 < m outside {v0, v1}
          have pick_two : ∃ v2 v3 : Nat, v2 < m ∧ v3 < m ∧
              v2 ≠ v0 ∧ v2 ≠ v1 ∧ v3 ≠ v0 ∧ v3 ≠ v1 ∧ v2 ≠ v3 := by
            have aux : ∀ a b : Nat, a < 4 → b < 4 →
                ∃ x y : Nat, x < 4 ∧ y < 4 ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ x ≠ y := by
              intro a b ha hb
              match a, b with
              | 0, 0 | 0, 1 | 1, 0 | 1, 1 => exact ⟨2, 3, by decide⟩
              | 0, 2 | 2, 0 => exact ⟨1, 3, by decide⟩
              | 0, 3 | 3, 0 => exact ⟨1, 2, by decide⟩
              | 1, 2 | 2, 1 => exact ⟨0, 3, by decide⟩
              | 1, 3 | 3, 1 => exact ⟨0, 2, by decide⟩
              | 2, 2 | 2, 3 | 3, 2 | 3, 3 => exact ⟨0, 1, by decide⟩
              | _ + 4, _ => omega
              | _, _ + 4 => omega
            let a := if v0 < 4 then v0 else 0
            let b := if v1 < 4 then v1 else 0
            have ha4 : a < 4 := by dsimp [a]; split <;> omega
            have hb4 : b < 4 := by dsimp [b]; split <;> omega
            obtain ⟨x, y, hx4, hy4, hxa, hxb, hya, hyb, hxy⟩ := aux a b ha4 hb4
            have hxv0 : x ≠ v0 := by dsimp [a] at hxa; split at hxa <;> omega
            have hxv1 : x ≠ v1 := by dsimp [b] at hxb; split at hxb <;> omega
            have hyv0 : y ≠ v0 := by dsimp [a] at hya; split at hya <;> omega
            have hyv1 : y ≠ v1 := by dsimp [b] at hyb; split at hyb <;> omega
            exact ⟨x, y, by omega, by omega, hxv0, hxv1, hyv0, hyv1, hxy⟩
          obtain ⟨v2, v3, hv2m, hv3m, h20, h21, h30, h31, h23⟩ := pick_two
          have h12 : shareNbr k adj v1 v2 = false := by
            cases h : shareNbr k adj v1 v2 with
            | false => rfl
            | true => exact False.elim (hC1 ⟨v2, hv2m, h21, h⟩)
          have h13 : shareNbr k adj v1 v3 = false := by
            cases h : shareNbr k adj v1 v3 with
            | false => rfl
            | true => exact False.elim (hC1 ⟨v3, hv3m, h31, h⟩)
          have h23_sh : shareNbr k adj v2 v3 = true :=
            shareNbr_of_disjoint_half adj heq rfl (hd1_min v2 hv2m h20) (hconn v3 hv3m) h12 h13
          -- Since v2 is disjoint from v1, nonNbrS v2 >= degI v1 = d1
          have hnon2_ge : d1 ≤ nonNbrS k adj v2 := by
            have hle_sub : ∀ l : List Nat,
                (∀ s ∈ l, adj v1 s = true → adj v2 s = false) →
                l.countP (fun s => adj v1 s) ≤ l.countP (fun s => !(adj v2 s)) := by
              intro l
              induction l with
              | nil => intro _; simp
              | cons a l ih =>
                  intro hf
                  have hfa := hf a (by simp)
                  have ih' := ih (fun s hs => hf s (by simp [hs]))
                  cases h1a : adj v1 a <;> cases h2a : adj v2 a <;>
                    simp [h1a, h2a] at hfa ⊢ <;> omega
            apply hle_sub (List.range k)
            intro s hs h1s
            cases h2s : adj v2 s with
            | false => rfl
            | true =>
                have hany : shareNbr k adj v1 v2 = true :=
                  List.any_eq_true.mpr ⟨s, hs, by simp [h1s, h2s]⟩
                rw [h12] at hany; cases hany
          have hov2 : 1 ≤ overlapCount k m adj v2 :=
            countP_range_pos_of_mem hv3m
              (by rw [Bool.and_eq_true]; exact ⟨decide_eq_true h23.symm, h23_sh⟩)
          refine ⟨v2, hv2m, ?_⟩
          dsimp [distEvenLB]
          omega

#print axioms wowii189_split_no_counterexample

end Wowii189Split
