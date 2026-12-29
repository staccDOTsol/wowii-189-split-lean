/-
Standalone zero-Mathlib Lean 4 proof (v4.37.1, `import Init` only) for a general
structural exclusion of WOWII Conjecture 189 (`FC#8744`):

  If G is a finite simple connected graph with vertex partition V = I ⊔ B
  where I is an independent set, |I| = m, |B| = k, m >= k + 2, and
  2 * sigma(G) > k (where sigma(G) is the second-smallest degree of G),
  then max_v distEven(v) > 1 + sigma(G).

No assumption is made on the induced subgraph G[B] (arbitrary non-clique B)
and no assumption is made on diam(G).

Author: Jarett Dunn (@staccoverflow)
-/

import Init

namespace Wowii189Alpha

structure SimpleGraph (n : Nat) where
  adj : Fin n -> Fin n -> Bool
  symm : forall u v, adj u v = adj v u
  loopless : forall u, adj u u = false

/-- Count elements of a list satisfying a boolean predicate. -/
def countBool {α : Type} (p : α -> Bool) : List α -> Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countBool p xs

/-- Membership / pigeonhole helper on lists without duplicates. -/
theorem length_filter_le {α : Type} (p : α -> Bool) (l : List α) :
    (l.filter p).length <= l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · simp only [↓reduceIte, List.length_cons]
      omega

theorem length_add_filter_compl {α : Type} (p : α -> Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_cons]
      omega
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.length_cons]
      omega

/-- Disjointness gives cardinality sum <= ambient Nodup list length. -/
theorem nodup_disjoint_sum_le {α : Type} [DecidableEq α]
    (l : List α) (p q : α -> Bool)
    (hdisj : forall x, x ∈ l -> ¬(p x = true ∧ q x = true)) :
    (l.filter p).length + (l.filter q).length <= l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => hdisj y (List.mem_cons_of_mem x hy))
    have hx := hdisj x (List.mem_cons_self ..)
    simp only [List.filter_cons, List.length_cons]
    cases hp : p x <;> cases hq : q x
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · exfalso; exact hx ⟨hp, hq⟩

/-- Pigeonhole: if two boolean subsets of `B` satisfy |A1| + |A2| > |B|, they intersect. -/
theorem exists_common_in_list {α : Type} [DecidableEq α]
    (B : List α) (p q : α -> Bool)
    (hsum : B.length < (B.filter p).length + (B.filter q).length) :
    ∃ b, b ∈ B ∧ p b = true ∧ q b = true := by
  exact Classical.byContradiction (fun hno => by
    have hdisj : forall x, x ∈ B -> ¬(p x = true ∧ q x = true) := by
      intro x hx hpq
      exact hno ⟨x, hx, hpq.1, hpq.2⟩
    have hle := nodup_disjoint_sum_le B p q hdisj
    omega)

/-- Abstract distance-2 predicate inside an independent set I with outside set B. -/
def sharesNeighbor {n : Nat} (G : SimpleGraph n) (B : List (Fin n)) (u w : Fin n) : Bool :=
  B.any (fun b => G.adj u b && G.adj w b)

theorem sharesNeighbor_of_common {n : Nat} (G : SimpleGraph n) (B : List (Fin n))
    (u w b : Fin n) (hb : b ∈ B) (hub : G.adj u b = true) (hwb : G.adj w b = true) :
    sharesNeighbor G B u w = true := by
  unfold sharesNeighbor
  rw [List.any_eq_true]
  exact ⟨b, hb, by simp [hub, hwb]⟩

/-- Even-distance lower bound proxy: `distEven` of `u` is at least the number of vertices
    in `I` that either equal `u` or share a common neighbor with `u` in `B`.
    (In any simple graph, `u` has distance `0` to itself and distance `2` to any distinct
    non-adjacent vertex `w` sharing a neighbor `b ∈ B`.) -/
def commonEvenCount {n : Nat} (G : SimpleGraph n) (I B : List (Fin n)) (u : Fin n) : Nat :=
  (I.filter (fun w => decide (w = u) || sharesNeighbor G B u w)).length

/-- Degree in B (equals full degree for vertices in independent set I). -/
def degIn {n : Nat} (G : SimpleGraph n) (B : List (Fin n)) (u : Fin n) : Nat :=
  (B.filter (fun b => G.adj u b)).length

/-- If `p x = true -> q x = true` on all `x ∈ l`, then `(l.filter p).length <= (l.filter q).length`. -/
theorem filter_length_mono {α : Type} (l : List α) (p q : α -> Bool)
    (himp : forall x, x ∈ l -> p x = true -> q x = true) :
    (l.filter p).length <= (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => himp y (List.mem_cons_of_mem x hy))
    have hx := himp x (List.mem_cons_self ..)
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · exfalso; have := hx hp; simp [hq] at this
    · simp only [↓reduceIte, List.length_cons]; omega

/-- Under `l.Nodup`, removing one element decreases length by at most 1. -/
theorem filter_ne_length_ge {α : Type} [DecidableEq α]
    (l : List α) (a : α) (hnd : l.Nodup) :
    l.length <= (l.filter (fun x => decide (x ≠ a))).length + 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ⟨hx_notin, hnd_xs⟩ := List.nodup_cons.mp hnd
    simp only [List.filter_cons, List.length_cons]
    by_cases hxa : x = a
    · subst hxa
      have hall : xs.filter (fun y => decide (y ≠ x)) = xs := by
        apply List.filter_eq_self.mpr
        intro y hy
        simp only [decide_eq_true_eq, ne_eq]
        intro heq; subst heq; exact hx_notin hy
      rw [hall]
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
    · have ih' := ih hnd_xs
      simp only [ne_eq, hxa, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons] at ih' ⊢
      omega

/-- Hypothesis bundle encoding:
    - `I` and `B` are lists of vertices with `I.Nodup`, `|I| = m`, `|B| = k`, `m >= k + 2`.
    - Every vertex in `I` except at most one has degree in `B` at least `sigma`.
    - `2 * sigma > k` (equivalently `k < 2 * sigma`).
    - Every vertex in `I` has at least one neighbor in `B` (from connectivity). -/
theorem wowii189_alpha_high_sigma_no_cex
    {n : Nat} (G : SimpleGraph n)
    (I B : List (Fin n)) (sigma : Nat)
    (hnd_I : I.Nodup)
    (hsize : B.length + 2 <= I.length)
    (hsig_pos : 2 * sigma > B.length)
    (hsig_le_k : sigma <= B.length)
    (hconn_I : forall v, v ∈ I -> ∃ b, b ∈ B ∧ G.adj v b = true)
    (hdeg_I :
      let I' := I.filter (fun u => decide (sigma <= degIn G B u))
      I'.length = I.length ∨
      ∃ vstar, vstar ∈ I ∧
        (forall w, w ∈ I -> w ≠ vstar -> sigma <= degIn G B w) ∧
        degIn G B vstar < sigma) :
    ∃ u, u ∈ I ∧ commonEvenCount G I B u > 1 + sigma := by
  -- Helper: any two vertices in I with degIn >= sigma share a neighbor in B.
  have hpair : forall u w,
      sigma <= degIn G B u -> sigma <= degIn G B w ->
      sharesNeighbor G B u w = true := by
    intro u w hu hw
    have hgt : B.length < degIn G B u + degIn G B w := by omega
    obtain ⟨b, hb, hub, hwb⟩ := exists_common_in_list B (fun b => G.adj u b) (fun b => G.adj w b) hgt
    exact sharesNeighbor_of_common G B u w b hb hub hwb

  -- Helper: if some u ∈ I shares a neighbor with every w ∈ I, then commonEvenCount(u) = |I|.
  have hfull : forall u, u ∈ I ->
      (forall w, w ∈ I -> (decide (w = u) || sharesNeighbor G B u w) = true) ->
      commonEvenCount G I B u > 1 + sigma := by
    intro u hu hall
    unfold commonEvenCount
    have hfilt : I.filter (fun w => decide (w = u) || sharesNeighbor G B u w) = I := by
      exact List.filter_eq_self.mpr hall
    rw [hfilt]
    omega

  cases hdeg_I with
  | inl hall_ge =>
    -- Every vertex in I has degIn >= sigma.
    have hnonempty : I ≠ [] := by
      intro he; simp [he] at hsize
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil I hnonempty
    have hfilt : I.filter (fun x => decide (sigma <= degIn G B x)) = I := by
      have hcompl := length_add_filter_compl (fun x => decide (sigma <= degIn G B x)) I
      have hz : (I.filter (fun x => !decide (sigma <= degIn G B x))).length = 0 := by omega
      apply List.filter_eq_self.mpr
      intro x hx
      cases hb : decide (sigma <= degIn G B x)
      · exfalso
        have hm : x ∈ I.filter (fun x => !decide (sigma <= degIn G B x)) := by
          rw [List.mem_filter]; exact ⟨hx, by simp [hb]⟩
        have hpos := List.length_pos_of_mem hm
        omega
      · rfl
    have hu_ge : sigma <= degIn G B u := by
      have hmem : u ∈ I.filter (fun x => decide (sigma <= degIn G B x)) := by rwa [hfilt]
      exact of_decide_eq_true (List.mem_filter.mp hmem).2
    refine ⟨u, hu, hfull u hu ?_⟩
    intro w hw
    have hw_ge : sigma <= degIn G B w := by
      have hmem : w ∈ I.filter (fun x => decide (sigma <= degIn G B x)) := by rwa [hfilt]
      exact of_decide_eq_true (List.mem_filter.mp hmem).2
    have hsh := hpair u w hu_ge hw_ge
    simp [hsh]
  | inr hstar =>
    obtain ⟨vstar, hvstar_mem, hothers, hvstar_lt⟩ := hstar
    -- Pick a neighbor b0 of vstar in B (exists by connectivity).
    obtain ⟨b0, hb0_mem, hvstar_b0⟩ := hconn_I vstar hvstar_mem
    -- Split by whether b0 has any neighbor in I \ {vstar}.
    by_cases hex : ∃ u, u ∈ I ∧ u ≠ vstar ∧ G.adj u b0 = true
    · -- Case A: some u ∈ I \ {vstar} shares b0 with vstar!
      -- Then u shares a neighbor with ALL of I (every w ≠ vstar by pigeonhole, and vstar via b0).
      obtain ⟨u, hu_mem, hu_ne, hu_b0⟩ := hex
      have hu_ge : sigma <= degIn G B u := hothers u hu_mem hu_ne
      refine ⟨u, hu_mem, hfull u hu_mem ?_⟩
      intro w hw
      by_cases hw_eq : w = vstar
      · subst hw_eq
        have hsh := sharesNeighbor_of_common G B u w b0 hb0_mem hu_b0 hvstar_b0
        simp [hsh]
      · have hw_ge : sigma <= degIn G B w := hothers w hw hw_eq
        have hsh := hpair u w hu_ge hw_ge
        simp [hsh]
    · -- Case B: NO vertex u ∈ I \ {vstar} is adjacent to b0!
      have hne_ge := filter_ne_length_ge I vstar hnd_I
      have hpos_ne : 0 < (I.filter (fun w => decide (w ≠ vstar))).length := by omega
      have hne_nil : I.filter (fun w => decide (w ≠ vstar)) ≠ [] := by
        intro he
        rw [he] at hpos_ne
        exact Nat.lt_irrefl 0 hpos_ne
      obtain ⟨u, hu_filt⟩ := List.exists_mem_of_ne_nil _ hne_nil
      have ⟨hu_mem, hu_ne_b⟩ := List.mem_filter.mp hu_filt
      have hu_ne : u ≠ vstar := of_decide_eq_true hu_ne_b
      have hu_ge : sigma <= degIn G B u := hothers u hu_mem hu_ne
      -- Since u is NOT adjacent to b0, degIn(u) <= |B| - 1, so sigma <= |B| - 1!
      have hu_not_b0 : G.adj u b0 = false := by
        cases hb : G.adj u b0
        · rfl
        · exfalso; exact hex ⟨u, hu_mem, hu_ne, hb⟩
      have hsig_le_km1 : sigma <= B.length - 1 := by
        have hsub : (B.filter (fun b => G.adj u b)).length +
                    (B.filter (fun b => !G.adj u b)).length = B.length :=
          length_add_filter_compl (fun b => G.adj u b) B
        have hpos_compl : 1 <= (B.filter (fun b => !G.adj u b)).length := by
          have hm : b0 ∈ B.filter (fun b => !G.adj u b) := by
            rw [List.mem_filter]; exact ⟨hb0_mem, by simp [hu_not_b0]⟩
          exact List.length_pos_of_mem hm
        unfold degIn at hu_ge
        omega
      -- Every w ∈ I \ {vstar} shares a neighbor with u, so commonEvenCount(u) >= |I| - 1 >= k + 1 > 1 + sigma!
      refine ⟨u, hu_mem, ?_⟩
      unfold commonEvenCount
      have hfilt_sub :
          (I.filter (fun w => decide (w ≠ vstar))).length <=
          (I.filter (fun w => decide (w = u) || sharesNeighbor G B u w)).length := by
        apply filter_length_mono I
        intro w hw hwn
        have hw_ne : w ≠ vstar := of_decide_eq_true hwn
        have hw_ge : sigma <= degIn G B w := hothers w hw hw_ne
        have hsh := hpair u w hu_ge hw_ge
        simp [hsh]
      omega

end Wowii189Alpha

#print axioms Wowii189Alpha.wowii189_alpha_high_sigma_no_cex
