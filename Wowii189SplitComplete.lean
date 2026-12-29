/-
WOWII Conjecture 189: Complete classification and Hamiltonian path proof for
ALL connected split graphs of diameter 3 (every |S| = k >= 1, every |I| = m >= 2).

Standalone zero-Mathlib Lean 4 (import Init only), Lean v4.37.1.
Zero `sorry`, zero `native_decide`, zero custom axioms.

Background:
- Diameter <= 2 is already settled by Ore's theorem for paths
  (`conjecture189.variants.ediam_le_two`).
- Split graphs with |I| >= |S| + 2 are ruled out by `Wowii189Split.lean`.
- This file closes ALL remaining connected split graphs (including |I| <= |S| + 1,
  and in fact ALL (k, m) uniformly):

Main theorems:
1. `wowii189_split_diam3_classification`:
   If G = (S, I) is a connected split graph (`S` clique of size `k >= 1`,
   `I` independent set of size `m >= 2`) with `diam(G) = 3` (witnessed by
   `u != v` in `I` with disjoint neighborhoods in `S`) and
   `max_{x in I} distEvenLB(x) <= 1 + sigma` (where at most one vertex of `I`
   has degree `< sigma`, which holds for the second-smallest degree `sigma(G)`),
   then either:
   - `m = 2`, OR
   - `m >= 3` and there exists `v in I` such that every `w in I \ {v}` has
     exact neighborhood `S \ N(v)` and `m - 1 <= |S \ N(v)|`.

2. `wowii189_split_diam3_has_ham_path`:
   Under the exact same hypotheses, `G` admits an explicit Hamiltonian path
   (represented as a duplicate-free list `p : List (Sum Nat Nat)` containing
   every `Sum.inl s` (`s < k`) and every `Sum.inr i` (`i < m`), with every
   consecutive pair adjacent in `G`).

Combined with `ediam_le_two` (Ore's theorem for paths), this proves WOWII
Conjecture 189 for ALL connected split graphs on `n >= 2` vertices.

Author: @staccoverflow
-/

import Init

namespace Wowii189SplitComplete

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

/-- Lower bound on `distEven(v)` for `v in I` in a connected split graph. -/
def distEvenLB (k m : Nat) (adj : Nat → Nat → Bool) (v : Nat) : Nat :=
  1 + nonNbrS k adj v + overlapCount k m adj v

/-- Split-graph vertex: `Sum.inl s` is in clique `S`, `Sum.inr i` is in `I`. -/
def SplitAdj (adj : Nat → Nat → Bool) : Sum Nat Nat → Sum Nat Nat → Bool
  | Sum.inl s1, Sum.inl s2 => decide (s1 ≠ s2)
  | Sum.inl s, Sum.inr i => adj i s
  | Sum.inr i, Sum.inl s => adj i s
  | Sum.inr _, Sum.inr _ => false

/-- Consecutive-adjacency predicate on a vertex list. -/
def IsWalk (adj : Nat → Nat → Bool) : List (Sum Nat Nat) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => SplitAdj adj x y = true ∧ IsWalk adj (y :: rest)

/-- Hamiltonian path predicate on split graph `(S, I)` with `|S| = k, |I| = m`. -/
def IsHamPath (k m : Nat) (adj : Nat → Nat → Bool) (p : List (Sum Nat Nat)) : Prop :=
  p.Nodup ∧
  IsWalk adj p ∧
  p.length = k + m ∧
  ∀ x : Sum Nat Nat, x ∈ p →
    match x with
    | Sum.inl s => s < k
    | Sum.inr i => i < m

/-! ### Basic counting and disjointness lemmas -/

theorem countP_add_countP_not {l : List Nat} (p : Nat → Bool) :
    l.countP p + l.countP (fun x => !(p x)) = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : p a <;> simp [h] <;> omega

theorem degI_add_nonNbrS (k : Nat) (adj : Nat → Nat → Bool) (v : Nat) :
    degI k adj v + nonNbrS k adj v = k := by
  have h := countP_add_countP_not (l := List.range k) (p := fun s => adj v s)
  simpa [degI, nonNbrS, List.length_range] using h

theorem shareNbr_comm (k : Nat) (adj : Nat → Nat → Bool) (v w : Nat) :
    shareNbr k adj v w = shareNbr k adj w v := by
  dsimp [shareNbr]
  congr 1; funext s; rw [Bool.and_comm]

theorem shareNbr_false_imp {k : Nat} {adj : Nat → Nat → Bool} {v w : Nat}
    (h : shareNbr k adj v w = false) {s : Nat} (hs : s < k) (hvs : adj v s = true) :
    adj w s = false := by
  cases hws : adj w s with
  | false => rfl
  | true =>
      have hany : shareNbr k adj v w = true :=
        List.any_eq_true.mpr ⟨s, List.mem_range.mpr hs, by simp [hvs, hws]⟩
      rw [h] at hany; cases hany

theorem countP_pos_of_mem {m w : Nat} {p : Nat → Bool} (hw : w < m) (hp : p w = true) :
    1 ≤ (List.range m).countP p := by
  have := List.countP_pos_iff.mpr ⟨w, List.mem_range.mpr hw, hp⟩
  omega

theorem deg_add_le_of_disjoint {k : Nat} {adj : Nat → Nat → Bool} {u v : Nat}
    (hdisj : shareNbr k adj u v = false) :
    degI k adj u + degI k adj v ≤ k := by
  have hle : ∀ l : List Nat, (∀ s ∈ l, adj u s = true → adj v s = false) →
      l.countP (fun s => adj u s) + l.countP (fun s => adj v s) ≤ l.length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
        intro hf
        have ha := hf a (by simp)
        have ih' := ih (fun s hs => hf s (by simp [hs]))
        cases hu : adj u a <;> cases hv : adj v a <;> simp [hu, hv] at ha ⊢ <;> omega
  have hbd := hle (List.range k) (fun s hs hus => shareNbr_false_imp hdisj (List.mem_range.mp hs) hus)
  simpa [degI, List.length_range] using hbd

theorem deg_le_nonNbrS_sub_of_disjoint_both {k : Nat} {adj : Nat → Nat → Bool} {u v w : Nat}
    (huv : shareNbr k adj u v = false)
    (huw : shareNbr k adj u w = false)
    (hvw : shareNbr k adj v w = false) :
    degI k adj u + degI k adj v + degI k adj w ≤ k := by
  have hle : ∀ l : List Nat,
      (∀ s ∈ l, adj u s = true → adj v s = false) →
      (∀ s ∈ l, adj u s = true → adj w s = false) →
      (∀ s ∈ l, adj v s = true → adj w s = false) →
      l.countP (fun s => adj u s) + l.countP (fun s => adj v s) +
        l.countP (fun s => adj w s) ≤ l.length := by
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
        cases hu : adj u a <;> cases hv : adj v a <;> cases hw : adj w a <;>
          simp [hu, hv, hw] at ha1 ha2 ha3 ⊢ <;> omega
  have hbd := hle (List.range k)
    (fun s hs => shareNbr_false_imp huv (List.mem_range.mp hs))
    (fun s hs => shareNbr_false_imp huw (List.mem_range.mp hs))
    (fun s hs => shareNbr_false_imp hvw (List.mem_range.mp hs))
  simpa [degI, List.length_range] using hbd

theorem pigeonhole_common_nbr {k : Nat} {adj : Nat → Nat → Bool} {v w : Nat}
    (hsum : k < degI k adj v + degI k adj w) :
    shareNbr k adj v w = true := by
  cases h : shareNbr k adj v w with
  | true => rfl
  | false =>
      have := deg_add_le_of_disjoint h
      omega

theorem eq_complement_of_disjoint_and_ge {k : Nat} {adj : Nat → Nat → Bool} {v w : Nat}
    (hdisj : shareNbr k adj v w = false)
    (hge : nonNbrS k adj v ≤ degI k adj w) :
    ∀ s : Nat, s < k → adj w s = !(adj v s) := by
  -- For every s < k, adj w s = true -> adj v s = false.
  have hsub : ∀ s : Nat, s < k → adj w s = true → adj v s = false := fun s hs hws =>
    shareNbr_false_imp (shareNbr_comm k adj v w ▸ hdisj) hs hws
  have hiff : ∀ l : List Nat,
      (∀ s ∈ l, adj w s = true → adj v s = false) →
      l.countP (fun s => !(adj v s)) ≤ l.countP (fun s => adj w s) →
      ∀ s ∈ l, adj w s = !(adj v s) := by
    intro l
    induction l with
    | nil => intro _ _ _ hs; cases hs
    | cons a l ih =>
        intro hf hcnt s hs
        have hfa := hf a (by simp)
        have hfl : ∀ t ∈ l, adj w t = true → adj v t = false := fun t ht => hf t (by simp [ht])
        have hle_l : ∀ m : List Nat, (∀ t ∈ m, adj w t = true → adj v t = false) →
            m.countP (fun t => adj w t) ≤ m.countP (fun t => !(adj v t)) := by
          intro m
          induction m with
          | nil => intro _; simp
          | cons b l' ihl =>
              intro hfm
              have hfb := hfm b (by simp)
              have := ihl (fun t ht => hfm t (by simp [ht]))
              cases hv : adj v b <;> cases hw : adj w b <;> simp [hv, hw] at hfb ⊢ <;> omega
        have hle_l' := hle_l l hfl
        cases hva : adj v a <;> cases hwa : adj w a
        · simp [hva, hwa] at hcnt
          omega
        · simp [hva, hwa] at hcnt hs ⊢
          rcases hs with rfl | hsl
          · simp [hva, hwa]
          · exact ih hfl (by omega) s hsl
        · simp [hva, hwa] at hcnt hs ⊢
          rcases hs with rfl | hsl
          · simp [hva, hwa]
          · exact ih hfl (by omega) s hsl
        · simp [hva, hwa] at hfa
  intro s hs
  exact hiff (List.range k) (fun t ht => hsub t (List.mem_range.mp ht)) hge s (List.mem_range.mpr hs)

theorem overlap_eq_sub_two {k m : Nat} {adj : Nat → Nat → Bool} {v u : Nat}
    (hv : v < m) (hu : u < m) (hvu : v ≠ u)
    (hcomp : ∀ w : Nat, w < m → w ≠ v → ∀ s : Nat, s < k → adj w s = !(adj v s))
    (hnon_pos : 1 ≤ nonNbrS k adj v) :
    m - 2 ≤ overlapCount k m adj u := by
  have hsh : ∀ w : Nat, w < m → w ≠ u → w ≠ v →
      (decide (w ≠ u) && shareNbr k adj u w) = true := by
    intro w hwm hwu hwv
    have hex : ∃ s ∈ List.range k, !(adj v s) = true :=
      List.countP_pos_iff.mp (by dsimp [nonNbrS] at hnon_pos; exact hnon_pos)
    obtain ⟨s, hs, hvs⟩ := hex
    have hus : adj u s = true := by
      rw [hcomp u hu hvu.symm s (List.mem_range.mp hs)]
      simpa using hvs
    have hws : adj w s = true := by
      rw [hcomp w hwm hwv s (List.mem_range.mp hs)]
      simpa using hvs
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hwu, List.any_eq_true.mpr ⟨s, hs, by simp [hus, hws]⟩⟩
  -- Count bad elements in range m (at most u and v)
  have hbad : ∀ l : List Nat, l.Nodup → (∀ w ∈ l, w < m) →
      l.countP (fun w => !(decide (w ≠ u) && shareNbr k adj u w)) ≤
        (if u ∈ l then 1 else 0) + (if v ∈ l then 1 else 0) := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons x l ih =>
        intro hnd hmem
        have ⟨hxn, hnd_l⟩ := List.nodup_cons.mp hnd
        have ih' := ih hnd_l (fun w hw => hmem w (by simp [hw]))
        have hxm : x < m := hmem x (by simp)
        by_cases hxu : x = u
        · subst x
          have h1 : (if u ∈ l then 1 else 0) = 0 := ite_eq_right hxn
          have h2 : (if u ∈ u :: l then 1 else 0) = 1 := ite_eq_left (by simp)
          have h3 : (if v ∈ u :: l then 1 else 0) = (if v ∈ l then 1 else 0) := by simp [hvu]
          simp only [List.countP_cons, h2, h3]
          rw [h1] at ih'
          cases hpx : (decide (u ≠ u) && shareNbr k adj u u) with
          | false => simp only [Bool.not_false, ↓reduceIte]; omega
          | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
        · by_cases hxv : x = v
          · subst x
            have h1 : (if v ∈ l then 1 else 0) = 0 := ite_eq_right hxn
            have h2 : (if v ∈ v :: l then 1 else 0) = 1 := ite_eq_left (by simp)
            have h3 : (if u ∈ v :: l then 1 else 0) = (if u ∈ l then 1 else 0) := by simp [hvu.symm]
            simp only [List.countP_cons, h2, h3]
            rw [h1] at ih'
            cases hpx : (decide (v ≠ u) && shareNbr k adj u v) with
            | false => simp only [Bool.not_false, ↓reduceIte]; omega
            | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; omega
          · have hpt := hsh x hxm hxu hxv
            have h1 : (if u ∈ x :: l then 1 else 0) = (if u ∈ l then 1 else 0) := by simp [Ne.symm hxu]
            have h2 : (if v ∈ x :: l then 1 else 0) = (if v ∈ l then 1 else 0) := by simp [Ne.symm hxv]
            simp only [List.countP_cons, hpt, h1, h2]
            simp only [Bool.not_true, Bool.false_eq_true, ite_false, Nat.add_zero]
            exact ih'
  have hb := hbad (List.range m) List.nodup_range (fun w hw => List.mem_range.mp hw)
  have h2 : (List.range m).countP (fun w => !(decide (w ≠ u) && shareNbr k adj u w)) ≤ 2 := by
    split at hb <;> split at hb <;> omega
  have hsum := countP_add_countP_not (l := List.range m) (fun w => decide (w ≠ u) && shareNbr k adj u w)
  rw [List.length_range] at hsum
  dsimp [overlapCount]
  have hsum' : (List.range m).countP (fun w => decide (¬w = u) && shareNbr k adj u w) +
      (List.range m).countP (fun w => !(decide (¬w = u) && shareNbr k adj u w)) = m := hsum
  have h2' : (List.range m).countP (fun w => !(decide (¬w = u) && shareNbr k adj u w)) ≤ 2 := h2
  omega

/-- Pick a third vertex `w < m` distinct from `u` and `v` when `m >= 3`. -/
theorem exists_third {m u v : Nat} (hm : 3 ≤ m) :
    ∃ w : Nat, w < m ∧ w ≠ u ∧ w ≠ v := by
  have aux : ∀ a b : Nat, a < 3 → b < 3 → ∃ x : Nat, x < 3 ∧ x ≠ a ∧ x ≠ b := by
    intro a b ha hb
    match a, b with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 => exact ⟨2, by decide⟩
    | 0, 2 | 2, 0 | 2, 2 => exact ⟨1, by decide⟩
    | 1, 2 | 2, 1 => exact ⟨0, by decide⟩
    | _ + 3, _ => omega
    | _, _ + 3 => omega
  let a := if u < 3 then u else 0
  let b := if v < 3 then v else 0
  have ha3 : a < 3 := by dsimp [a]; split <;> omega
  have hb3 : b < 3 := by dsimp [b]; split <;> omega
  obtain ⟨x, hx3, hxa, hxb⟩ := aux a b ha3 hb3
  exact ⟨x, by omega,
    by dsimp [a] at hxa; split at hxa <;> omega,
    by dsimp [b] at hxb; split at hxb <;> omega⟩

/-! ### Theorem 1: Complete classification of diam = 3 split graphs satisfying WOWII 189 -/

/-- Exact classification of ALL connected split graphs `G = (S, I)` of diameter 3
satisfying `max_{x in I} distEvenLB(x) <= 1 + sigma`. -/
theorem wowii189_split_diam3_classification
    (k m : Nat) (adj : Nat → Nat → Bool)
    (_hk : 1 ≤ k) (hm : 2 ≤ m)
    (hconn : ∀ x : Nat, x < m → 1 ≤ degI k adj x)
    (sigma : Nat)
    (hsigma_I : ∀ x y : Nat, x < m → y < m → x ≠ y →
      degI k adj x < sigma → sigma ≤ degI k adj y)
    (h189 : ∀ x : Nat, x < m → distEvenLB k m adj x ≤ 1 + sigma)
    (u v : Nat) (hu : u < m) (hv : v < m) (huv : u ≠ v)
    (hdisj : shareNbr k adj u v = false) :
    m = 2 ∨
    (3 ≤ m ∧ ∃ v0 : Nat, v0 < m ∧
      (∀ w : Nat, w < m → w ≠ v0 → ∀ s : Nat, s < k → adj w s = !(adj v0 s)) ∧
      m - 1 ≤ nonNbrS k adj v0) := by
  -- Helper: handle the case where the smaller vertex has degree < sigma
  have case_lt : ∀ (a b : Nat), a < m → b < m → a ≠ b →
      shareNbr k adj a b = false → degI k adj a < sigma →
      m = 2 ∨ (3 ≤ m ∧ ∃ v0 : Nat, v0 < m ∧
        (∀ w : Nat, w < m → w ≠ v0 → ∀ s : Nat, s < k → adj w s = !(adj v0 s)) ∧
        m - 1 ≤ nonNbrS k adj v0) := by
    intro a b ha hb hab hdisj_ab ha_lt
    have hall_ge : ∀ w : Nat, w < m → w ≠ a → sigma ≤ degI k adj w :=
      fun w hw hwa => hsigma_I a w ha hw hwa.symm ha_lt
    have hbd_a := h189 a ha
    have hnon_a := degI_add_nonNbrS k adj a
    dsimp [distEvenLB] at hbd_a
    -- If overlapCount a >= 1, then some w != a overlaps a, yet deg w + deg a >= sigma + deg a > k
    have hov_zero : overlapCount k m adj a = 0 := by
      cases hov : overlapCount k m adj a with
      | zero => rfl
      | succ t =>
          have hsum_gt : k < degI k adj a + degI k adj b := by
            have hgb := hall_ge b hb hab.symm
            omega
          have hsh := pigeonhole_common_nbr hsum_gt
          rw [hdisj_ab] at hsh; cases hsh
    -- So no w != a overlaps a
    have hall_disj : ∀ w : Nat, w < m → w ≠ a → shareNbr k adj a w = false := by
      intro w hw hwa
      cases hsh : shareNbr k adj a w with
      | false => rfl
      | true =>
          have hpos := countP_pos_of_mem hw
            (p := fun x => decide (x ≠ a) && shareNbr k adj a x)
            (by rw [Bool.and_eq_true]; exact ⟨decide_eq_true hwa, hsh⟩)
          have hpos' : 1 ≤ overlapCount k m adj a := hpos
          omega
    -- Every w != a satisfies nonNbrS a <= sigma <= deg w, hence N(w) = S \ N(a)
    have hcomp : ∀ w : Nat, w < m → w ≠ a → ∀ s : Nat, s < k → adj w s = !(adj a s) := by
      intro w hw hwa
      exact eq_complement_of_disjoint_and_ge (hall_disj w hw hwa)
        (by have := hall_ge w hw hwa; omega)
    by_cases hm2 : m = 2
    · exact Or.inl hm2
    · refine Or.inr ⟨by omega, a, ha, hcomp, ?_⟩
      -- Bound m - 1 <= nonNbrS a using distEvenLB b <= 1 + sigma
      have hnon_pos : 1 ≤ nonNbrS k adj a := by
        have hdb := hconn b hb
        have hle := deg_add_le_of_disjoint hdisj_ab
        omega
      have hov_b := overlap_eq_sub_two ha hb hab hcomp hnon_pos
      have hdb_eq : degI k adj b = nonNbrS k adj a := by
        dsimp [degI, nonNbrS]
        exact List.countP_congr (fun s hs => by
          rw [hcomp b hb hab.symm s (List.mem_range.mp hs)])
      have hbd_b := h189 b hb
      have hnon_b := degI_add_nonNbrS k adj b
      dsimp [distEvenLB] at hbd_b
      have hda_pos := hconn a ha
      have hsigma_eq : sigma = nonNbrS k adj a := by
        have h1 := hall_ge b hb hab.symm
        omega
      omega
  -- Split on whether deg u < sigma or deg v < sigma
  by_cases hu_lt : degI k adj u < sigma
  · exact case_lt u v hu hv huv hdisj hu_lt
  · by_cases hv_lt : degI k adj v < sigma
    · exact case_lt v u hv hu huv.symm (shareNbr_comm k adj u v ▸ hdisj) hv_lt
    · -- Both deg u >= sigma and deg v >= sigma
      have hgu : sigma ≤ degI k adj u := by omega
      have hgv : sigma ≤ degI k adj v := by omega
      have hduv := deg_add_le_of_disjoint hdisj
      have hbu := h189 u hu
      have hbv := h189 v hv
      have hnu := degI_add_nonNbrS k adj u
      have hnv := degI_add_nonNbrS k adj v
      dsimp [distEvenLB] at hbu hbv
      -- Forces ov(u) = 0, ov(v) = 0, and deg u + deg v = k
      have hsum_eq : degI k adj u + degI k adj v = k := by omega
      have hovu_0 : overlapCount k m adj u = 0 := by omega
      have hovv_0 : overlapCount k m adj v = 0 := by omega
      -- Now m cannot be >= 3
      by_cases hm2 : m = 2
      · exact Or.inl hm2
      · obtain ⟨w, hwm, hwu, hwv⟩ := exists_third (u := u) (v := v) (by omega : 3 ≤ m)
        have hdisj_uw : shareNbr k adj u w = false := by
          cases h : shareNbr k adj u w with
          | false => rfl
          | true =>
              have hpos : 1 ≤ overlapCount k m adj u := countP_pos_of_mem hwm
                (by rw [Bool.and_eq_true]; exact ⟨decide_eq_true hwu, h⟩)
              omega
        have hdisj_vw : shareNbr k adj v w = false := by
          cases h : shareNbr k adj v w with
          | false => rfl
          | true =>
              have hpos : 1 ≤ overlapCount k m adj v := countP_pos_of_mem hwm
                (by rw [Bool.and_eq_true]; exact ⟨decide_eq_true hwv, h⟩)
              omega
        have h3 := deg_le_nonNbrS_sub_of_disjoint_both hdisj hdisj_uw hdisj_vw
        have hdw_pos := hconn w hwm
        omega

/-! ### Theorem 2: Explicit Hamiltonian path construction for both cases -/

/-- A list of distinct clique vertices `S` forms a walk (every pair is adjacent). -/
theorem clique_isWalk (adj : Nat → Nat → Bool) (ls : List Nat) (hnd : ls.Nodup) :
    IsWalk adj (ls.map Sum.inl) := by
  induction ls with
  | nil => trivial
  | cons a l ih =>
      have ⟨han, hnd_l⟩ := List.nodup_cons.mp hnd
      cases l with
      | nil => trivial
      | cons b rest =>
          have hne : a ≠ b := fun h => han (by simp [h])
          exact ⟨decide_eq_true hne, ih hnd_l⟩

/-- Append two walks when the last vertex of the first is adjacent to the head of the second. -/
theorem isWalk_append (adj : Nat → Nat → Bool) {p q : List (Sum Nat Nat)}
    (hp : IsWalk adj p) (hq : IsWalk adj q)
    (hlink : ∀ a b, p.getLast? = some a → q.head? = some b → SplitAdj adj a b = true) :
    IsWalk adj (p ++ q) := by
  induction p with
  | nil => simpa using hq
  | cons x rest ih =>
      cases rest with
      | nil =>
          cases q with
          | nil => exact hp
          | cons y qrest =>
              exact ⟨hlink x y rfl rfl, hq⟩
      | cons y rest2 =>
          exact ⟨hp.1, ih hp.2 (fun a b ha hb => hlink a b ha hb)⟩

/-- Explicit Hamiltonian path in the `m = 2` case (disjoint nonempty `N(0), N(1)`). -/
theorem hamPath_of_m_eq_2 (k : Nat) (adj : Nat → Nat → Bool)
    (hconn : ∀ x : Nat, x < 2 → 1 ≤ degI k adj x)
    (hdisj : shareNbr k adj 0 1 = false) :
    ∃ p : List (Sum Nat Nat), IsHamPath k 2 adj p := by
  -- Pick s0 in N(0) and s1 in N(1); since disjoint, s0 != s1
  have hex0 : ∃ s ∈ List.range k, adj 0 s = true :=
    List.countP_pos_iff.mp (hconn 0 (by decide))
  have hex1 : ∃ s ∈ List.range k, adj 1 s = true :=
    List.countP_pos_iff.mp (hconn 1 (by decide))
  obtain ⟨s0, hs0m, h0s0⟩ := hex0
  obtain ⟨s1, hs1m, h1s1⟩ := hex1
  have hs0k : s0 < k := List.mem_range.mp hs0m
  have hs1k : s1 < k := List.mem_range.mp hs1m
  have h01 : s0 ≠ s1 := by
    intro heq; subst heq
    have := shareNbr_false_imp hdisj hs0k h0s0
    rw [h1s1] at this; cases this
  let mid := (List.range k).filter (fun s => decide (s ≠ s0) && decide (s ≠ s1))
  let sList := s0 :: (mid ++ [s1])
  let p := Sum.inr 0 :: (sList.map Sum.inl ++ [Sum.inr 1])
  have hmid_nd : mid.Nodup := List.Pairwise.filter _ List.nodup_range
  have hs0_notin : s0 ∉ mid ++ [s1] := by
    simp only [List.mem_append, List.mem_singleton, mid, List.mem_filter, Bool.and_eq_true]
    rintro (⟨_, h, _⟩ | h)
    · exact of_decide_eq_true h rfl
    · exact h01 h
  have hs1_notin : s1 ∉ mid := by
    simp only [mid, List.mem_filter, Bool.and_eq_true]
    rintro ⟨_, _, h⟩
    exact of_decide_eq_true h rfl
  have hs_nd : sList.Nodup := by
    refine List.nodup_cons.mpr ⟨hs0_notin, List.nodup_append.mpr ⟨hmid_nd, by simp, ?_⟩⟩
    intro a ha b hb; simp at hb; subst b; intro heq; subst a; exact hs1_notin ha
  have hs_len : sList.length = k := by
    have hcount : mid.length + 2 = (List.range k).length := by
      have hbad : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x < k) →
          l.length = (l.filter (fun s => decide (s ≠ s0) && decide (s ≠ s1))).length +
            (if s0 ∈ l then 1 else 0) + (if s1 ∈ l then 1 else 0) := by
        intro l
        induction l with
        | nil => intro _ _; simp
        | cons x l ih =>
            intro hnd hm
            have ⟨hxn, hnd_l⟩ := List.nodup_cons.mp hnd
            have ih' := ih hnd_l (fun y hy => hm y (by simp [hy]))
            by_cases hx0 : x = s0
            · subst x
              have h1 : (if s0 ∈ l then 1 else 0) = 0 := ite_eq_right hxn
              have h2 : (if s0 ∈ s0 :: l then 1 else 0) = 1 := ite_eq_left (by simp)
              have h3 : (if s1 ∈ s0 :: l then 1 else 0) = (if s1 ∈ l then 1 else 0) := by
                simp [h01.symm]
              have hcond : (decide (s0 ≠ s0) && decide (s0 ≠ s1)) = false := by simp
              rw [List.filter_cons_of_neg (p := fun s => decide (s ≠ s0) && decide (s ≠ s1)) (by simp)]
              simp only [List.length_cons, h2, h3]
              rw [h1] at ih'; omega
            · by_cases hx1 : x = s1
              · subst x
                have h1 : (if s1 ∈ l then 1 else 0) = 0 := ite_eq_right hxn
                have h2 : (if s1 ∈ s1 :: l then 1 else 0) = 1 := ite_eq_left (by simp)
                have h3 : (if s0 ∈ s1 :: l then 1 else 0) = (if s0 ∈ l then 1 else 0) := by
                  simp [h01]
                have hcond : (decide (s1 ≠ s0) && decide (s1 ≠ s1)) = false := by simp
                rw [List.filter_cons_of_neg (p := fun s => decide (s ≠ s0) && decide (s ≠ s1)) (by simp)]
                simp only [List.length_cons, h2, h3]
                rw [h1] at ih'; omega
              · have hcond : (decide (x ≠ s0) && decide (x ≠ s1)) = true := by
                  rw [Bool.and_eq_true]; exact ⟨decide_eq_true hx0, decide_eq_true hx1⟩
                have h1 : (if s0 ∈ x :: l then 1 else 0) = (if s0 ∈ l then 1 else 0) := by
                  simp [Ne.symm hx0]
                have h2 : (if s1 ∈ x :: l then 1 else 0) = (if s1 ∈ l then 1 else 0) := by
                  simp [Ne.symm hx1]
                rw [List.filter_cons_of_pos (p := fun s => decide (s ≠ s0) && decide (s ≠ s1)) hcond]
                simp only [List.length_cons, h1, h2]
                omega
      have := hbad (List.range k) List.nodup_range (fun x hx => List.mem_range.mp hx)
      rw [ite_eq_left hs0m, ite_eq_left hs1m] at this
      exact this.symm
    rw [List.length_range] at hcount
    simp [sList]; omega
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · -- Nodup
    have hmap_nd : (sList.map (Sum.inl : Nat → Sum Nat Nat)).Nodup :=
      List.Pairwise.map (Sum.inl : Nat → Sum Nat Nat) (fun _ _ h heq => h (Sum.inl.inj heq)) hs_nd
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hmap_nd, by simp, ?_⟩⟩
    · simp only [List.mem_append, List.mem_map, List.mem_singleton]
      rintro (⟨_, _, h⟩ | h) <;> cases h
    · intro a ha b hb; simp at hb; subst b
      simp only [List.mem_map] at ha; obtain ⟨_, _, h⟩ := ha; cases h; intro heq; cases heq
  · -- IsWalk
    have hw_s : IsWalk adj (sList.map Sum.inl) := clique_isWalk adj sList hs_nd
    have hlink_end : ∀ a b, (sList.map Sum.inl).getLast? = some a →
        ([Sum.inr 1] : List (Sum Nat Nat)).head? = some b → SplitAdj adj a b = true := by
      intro a b ha hb
      simp at hb; subst b
      have : (sList.map (Sum.inl : Nat → Sum Nat Nat)).getLast? = some (Sum.inl s1) := by
        simp [sList, List.map_append, List.getLast?_cons_of_ne_nil]
      rw [this] at ha; cases ha
      exact h1s1
    have hw_tail := isWalk_append adj hw_s (by trivial : IsWalk adj [Sum.inr 1]) hlink_end
    exact ⟨h0s0, hw_tail⟩
  · -- length
    simp [p, hs_len]
  · -- valid vertices
    intro x hx
    simp only [p, List.mem_cons, List.mem_append, List.mem_map] at hx
    rcases hx with rfl | ⟨s, hs, rfl⟩ | hx1
    · show 0 < 2; decide
    · simp only [sList, List.mem_cons, List.mem_append, mid, List.mem_filter] at hs
      rcases hs with rfl | ⟨hsm, _⟩ | hs1
      · exact hs0k
      · exact List.mem_range.mp hsm
      · rcases hs1 with rfl | h
        · exact hs1k
        · cases h
    · cases hx1 with
      | inl h => subst h; show 1 < 2; decide
      | inr h => cases h

/-- Interleave `ss` (clique `S`) and `is` (independent set `I`), starting in `S`. -/
def interleaveS : List Nat → List Nat → List (Sum Nat Nat)
  | [], _ => []
  | s :: srest, [] => Sum.inl s :: interleaveS srest []
  | s :: srest, i :: irest => Sum.inl s :: Sum.inr i :: interleaveS srest irest

theorem interleaveS_isWalk (adj : Nat → Nat → Bool) (ss is : List Nat)
    (hnd : ss.Nodup)
    (hadj : ∀ i ∈ is, ∀ s ∈ ss, adj i s = true) :
    IsWalk adj (interleaveS ss is) := by
  induction ss generalizing is with
  | nil => trivial
  | cons s srest ih =>
      have ⟨hsn, hnd_rest⟩ := List.nodup_cons.mp hnd
      cases is with
      | nil =>
          have hrest := ih [] hnd_rest (fun i hi => by cases hi)
          cases srest with
          | nil => trivial
          | cons s2 srest2 =>
              have hne : s ≠ s2 := fun h => hsn (by simp [h])
              exact ⟨decide_eq_true hne, hrest⟩
      | cons i irest =>
          have h1 : adj i s = true := hadj i (by simp) s (by simp)
          have hrest := ih irest hnd_rest (fun a ha b hb => hadj a (by simp [ha]) b (by simp [hb]))
          cases srest with
          | nil => exact ⟨h1, trivial⟩
          | cons s2 srest2 =>
              have h2 : adj i s2 = true := hadj i (by simp) s2 (by simp)
              cases irest with
              | nil => exact ⟨h1, h2, hrest⟩
              | cons i2 irest2 => exact ⟨h1, h2, hrest⟩

theorem interleaveS_length (ss is : List Nat) (h : is.length ≤ ss.length) :
    (interleaveS ss is).length = ss.length + is.length := by
  induction ss generalizing is with
  | nil =>
      cases is with
      | nil => simp [interleaveS]
      | cons _ _ => simp at h
  | cons s srest ih =>
      cases is with
      | nil =>
          simp only [interleaveS, List.length_cons, List.length_nil]
          have := ih [] (by simp)
          simp at this
          omega
      | cons i irest =>
          simp only [interleaveS, List.length_cons] at h ⊢
          have := ih irest (by omega)
          omega

theorem mem_interleaveS {x : Sum Nat Nat} {ss is : List Nat} (h : x ∈ interleaveS ss is) :
    (∃ s ∈ ss, x = Sum.inl s) ∨ (∃ i ∈ is, x = Sum.inr i) := by
  induction ss generalizing is with
  | nil => simp [interleaveS] at h
  | cons s srest ih =>
      cases is with
      | nil =>
          simp [interleaveS] at h
          rcases h with rfl | hrest
          · exact Or.inl ⟨s, by simp, rfl⟩
          · rcases ih hrest with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
            · exact Or.inl ⟨a, by simp [ha], rfl⟩
            · cases hb
      | cons i irest =>
          simp [interleaveS] at h
          rcases h with rfl | rfl | hrest
          · exact Or.inl ⟨s, by simp, rfl⟩
          · exact Or.inr ⟨i, by simp, rfl⟩
          · rcases ih hrest with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
            · exact Or.inl ⟨a, by simp [ha], rfl⟩
            · exact Or.inr ⟨b, by simp [hb], rfl⟩

theorem interleaveS_nodup {ss is : List Nat} (hs : ss.Nodup) (hi : is.Nodup) :
    (interleaveS ss is).Nodup := by
  induction ss generalizing is with
  | nil => simp [interleaveS]
  | cons s srest ih =>
      have ⟨hsn, hs'⟩ := List.nodup_cons.mp hs
      cases is with
      | nil =>
          simp only [interleaveS, List.nodup_cons]
          refine ⟨?_, ih hs' (by simp)⟩
          intro hm
          rcases mem_interleaveS hm with ⟨a, ha, heq⟩ | ⟨_, hb, _⟩
          · cases heq; exact hsn ha
          · cases hb
      | cons i irest =>
          have ⟨hin, hi'⟩ := List.nodup_cons.mp hi
          simp only [interleaveS, List.nodup_cons, List.mem_cons]
          refine ⟨?_, ?_, ih hs' hi'⟩
          · rintro (heq | hm)
            · cases heq
            · rcases mem_interleaveS hm with ⟨a, ha, heq⟩ | ⟨_, _, heq⟩
              · cases heq; exact hsn ha
              · cases heq
          · intro hm
            rcases mem_interleaveS hm with ⟨_, _, heq⟩ | ⟨b, hb, heq⟩
            · cases heq
            · cases heq; exact hin hb

/-- Explicit Hamiltonian path in the `m >= 3` classified case:
`[v0] ++ N(v0) ++ interleaveS (S \ N(v0)) (I \ {v0})`. -/
theorem hamPath_of_classified (k m v0 : Nat) (adj : Nat → Nat → Bool)
    (hv0 : v0 < m)
    (hconn : 1 ≤ degI k adj v0)
    (hcomp : ∀ w : Nat, w < m → w ≠ v0 → ∀ s : Nat, s < k → adj w s = !(adj v0 s))
    (hcap : m - 1 ≤ nonNbrS k adj v0) :
    ∃ p : List (Sum Nat Nat), IsHamPath k m adj p := by
  let nv0 := (List.range k).filter (fun s => adj v0 s)
  let compS := (List.range k).filter (fun s => !(adj v0 s))
  let otherI := (List.range m).filter (fun w => decide (w ≠ v0))
  have hnv0_len : nv0.length = degI k adj v0 := by simp [nv0, degI, List.countP_eq_length_filter]
  have hcomp_len : compS.length = nonNbrS k adj v0 := by simp [compS, nonNbrS, List.countP_eq_length_filter]
  have hother_len : otherI.length = m - 1 := by
    have hbad : ∀ l : List Nat, l.Nodup →
        l.length = (l.filter (fun w => decide (w ≠ v0))).length + (if v0 ∈ l then 1 else 0) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x l ih =>
          intro hnd
          have ⟨hxn, hnd_l⟩ := List.nodup_cons.mp hnd
          have ih' := ih hnd_l
          by_cases hx : x = v0
          · subst x
            have h1 : (if v0 ∈ l then 1 else 0) = 0 := ite_eq_right hxn
            have h2 : (if v0 ∈ v0 :: l then 1 else 0) = 1 := ite_eq_left (by simp)
            simp only [List.length_cons, List.filter_cons, h2]
            rw [h1] at ih'; simp; omega
          · have h1 : (if v0 ∈ x :: l then 1 else 0) = (if v0 ∈ l then 1 else 0) := by
              simp [Ne.symm hx]
            have hcond : decide (x ≠ v0) = true := decide_eq_true hx
            rw [List.filter_cons_of_pos (p := fun w => decide (w ≠ v0)) hcond]
            simp only [List.length_cons, h1]
            omega
    have := hbad (List.range m) List.nodup_range
    rw [List.length_range, ite_eq_left (List.mem_range.mpr hv0)] at this
    dsimp [otherI]
    have this' : m = (List.filter (fun w => decide (¬w = v0)) (List.range m)).length + 1 := this
    omega
  have hfit : otherI.length ≤ compS.length := by omega
  let leftP := Sum.inr v0 :: nv0.map Sum.inl
  let rightP := interleaveS compS otherI
  let p := leftP ++ rightP
  have hnv0_nd : nv0.Nodup := List.Pairwise.filter _ List.nodup_range
  have hcomp_nd : compS.Nodup := List.Pairwise.filter _ List.nodup_range
  have hother_nd : otherI.Nodup := List.Pairwise.filter _ List.nodup_range
  have hnv0_ne : nv0 ≠ [] := fun h => by rw [h] at hnv0_len; simp at hnv0_len; omega
  have hadj_all : ∀ i ∈ otherI, ∀ s ∈ compS, adj i s = true := by
    intro i hi s hs
    have him := List.mem_filter.mp hi
    have hsm := List.mem_filter.mp hs
    rw [hcomp i (List.mem_range.mp him.1) (of_decide_eq_true him.2) s (List.mem_range.mp hsm.1)]
    exact hsm.2
  have hdisj_nv0_comp : ∀ s, s ∈ nv0 → s ∉ compS := by
    intro s hs1 hs2
    have h1 := (List.mem_filter.mp hs1).2
    have h2 := (List.mem_filter.mp hs2).2
    simp [h1] at h2
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · -- Nodup
    have hleft_nd : leftP.Nodup := List.nodup_cons.mpr
      ⟨by simp [List.mem_map], List.Pairwise.map Sum.inl (fun _ _ h heq => h (Sum.inl.inj heq)) hnv0_nd⟩
    have hright_nd : rightP.Nodup := interleaveS_nodup hcomp_nd hother_nd
    refine List.nodup_append.mpr ⟨hleft_nd, hright_nd, ?_⟩
    intro a ha b hb heq; subst b
    simp only [leftP, List.mem_cons, List.mem_map] at ha
    rcases ha with rfl | ⟨s, hs_nv0, rfl⟩
    · rcases mem_interleaveS hb with ⟨_, _, he⟩ | ⟨i, hi, he⟩
      · cases he
      · cases he; exact of_decide_eq_true (List.mem_filter.mp hi).2 rfl
    · rcases mem_interleaveS hb with ⟨t, ht_comp, he⟩ | ⟨_, _, he⟩
      · cases he; exact hdisj_nv0_comp s hs_nv0 ht_comp
      · cases he
  · -- IsWalk
    have hw_left : IsWalk adj leftP := by
      simp only [leftP]
      cases hnv : nv0 with
      | nil => exact False.elim (hnv0_ne hnv)
      | cons s0 rest =>
          have hs0_adj : adj v0 s0 = true := by
            have hm : s0 ∈ nv0 := by rw [hnv]; simp
            exact (List.mem_filter.mp hm).2
          have hnd' : (s0 :: rest).Nodup := hnv ▸ hnv0_nd
          exact ⟨hs0_adj, clique_isWalk adj (s0 :: rest) hnd'⟩
    have hw_right : IsWalk adj rightP := interleaveS_isWalk adj compS otherI hcomp_nd hadj_all
    have hlink : ∀ a b, leftP.getLast? = some a → rightP.head? = some b →
        SplitAdj adj a b = true := by
      intro a b ha hb
      have hne_map : (nv0.map (Sum.inl : Nat → Sum Nat Nat)) ≠ [] := by simp [hnv0_ne]
      simp only [leftP] at ha
      rw [List.getLast?_cons_of_ne_nil hne_map] at ha
      have ha_mem := List.mem_of_getLast? ha
      simp only [List.mem_map] at ha_mem
      obtain ⟨s, hs_nv0, rfl⟩ := ha_mem
      cases hcs : compS with
      | nil => simp [rightP, hcs, interleaveS] at hb
      | cons c0 crest =>
          have hc0_comp : c0 ∈ compS := by rw [hcs]; simp
          cases hoi : otherI with
          | nil =>
              simp [rightP, hcs, hoi, interleaveS] at hb; subst b
              exact decide_eq_true (fun h => hdisj_nv0_comp s hs_nv0 (h ▸ hc0_comp))
          | cons i0 irest =>
              simp [rightP, hcs, hoi, interleaveS] at hb; subst b
              exact decide_eq_true (fun h => hdisj_nv0_comp s hs_nv0 (h ▸ hc0_comp))
    exact isWalk_append adj hw_left hw_right hlink
  · -- length
    simp only [p, leftP, rightP, List.length_append, List.length_cons, List.length_map]
    have hr_len := interleaveS_length compS otherI hfit
    have hsum := degI_add_nonNbrS k adj v0
    have hvm : 1 ≤ m := by omega
    omega
  · -- valid vertices
    intro x hx
    simp only [p, leftP, rightP, List.mem_append, List.mem_cons, List.mem_map] at hx
    rcases hx with (rfl | ⟨s, hs, rfl⟩) | hr
    · exact hv0
    · exact List.mem_range.mp (List.mem_filter.mp hs).1
    · rcases mem_interleaveS hr with ⟨s, hs, rfl⟩ | ⟨i, hi, rfl⟩
      · exact List.mem_range.mp (List.mem_filter.mp hs).1
      · exact List.mem_range.mp (List.mem_filter.mp hi).1

/-- Complete WOWII 189 theorem for ALL connected split graphs of diameter 3
(every `k >= 1`, every `m >= 2`):
the WOWII 189 degree/even-distance hypothesis implies existence of an explicit
Hamiltonian path. Combined with `conjecture189.variants.ediam_le_two` (Ore's
theorem for paths), this resolves WOWII Conjecture 189 for ALL connected split
graphs on `n >= 2` vertices. -/
theorem wowii189_split_diam3_has_ham_path
    (k m : Nat) (adj : Nat → Nat → Bool)
    (hk : 1 ≤ k) (hm : 2 ≤ m)
    (hconn : ∀ x : Nat, x < m → 1 ≤ degI k adj x)
    (sigma : Nat)
    (hsigma_I : ∀ x y : Nat, x < m → y < m → x ≠ y →
      degI k adj x < sigma → sigma ≤ degI k adj y)
    (h189 : ∀ x : Nat, x < m → distEvenLB k m adj x ≤ 1 + sigma)
    (u v : Nat) (hu : u < m) (hv : v < m) (huv : u ≠ v)
    (hdisj : shareNbr k adj u v = false) :
    ∃ p : List (Sum Nat Nat), IsHamPath k m adj p := by
  rcases wowii189_split_diam3_classification k m adj hk hm hconn sigma hsigma_I h189 u v hu hv huv hdisj
    with rfl | ⟨_, v0, hv0, hcomp, hcap⟩
  · -- m = 2: {u, v} = {0, 1}
    have h01_disj : shareNbr k adj 0 1 = false := by
      have : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdisj
      · exact shareNbr_comm k adj 1 0 ▸ hdisj
    exact hamPath_of_m_eq_2 k adj hconn h01_disj
  · exact hamPath_of_classified k m v0 adj hv0 (hconn v0 hv0) hcomp hcap

#print axioms wowii189_split_diam3_classification
#print axioms wowii189_split_diam3_has_ham_path

end Wowii189SplitComplete
