/-
WOWII Conjecture 189: Complete proof for ALL connected co-bipartite graphs.

Standalone zero-Mathlib Lean 4 (import Init only), Lean v4.37.1.
Zero `sorry`, zero `native_decide`, zero custom axioms.

Theorem (`cobipartite_has_ham_path`):
Every finite simple connected co-bipartite graph `G = (A, B)` (where `A` is a
clique of size `a >= 1`, `B` is a clique of size `b >= 1`, and there is at
least one edge `(a0, b0)` between `A` and `B`) admits an explicit duplicate-free
Hamiltonian path, unconditionally, even without the WOWII 189 hypothesis.

Proof:
`((A \ {a0}) ++ [a0]) ++ ([b0] ++ (B \ {b0}))`.
Every consecutive pair inside `A` is adjacent (clique), `(a0, b0)` is an edge
by connectivity, and every consecutive pair inside `B` is adjacent (clique).

Author: @staccoverflow
-/

import Init

namespace Wowii189CoBipartite

/-- Co-bipartite graph adjacency: `Sum.inl x` in clique `A`, `Sum.inr y` in clique `B`. -/
def CoBipAdj (cross : Nat → Nat → Bool) : Sum Nat Nat → Sum Nat Nat → Bool
  | Sum.inl x1, Sum.inl x2 => decide (x1 ≠ x2)
  | Sum.inr y1, Sum.inr y2 => decide (y1 ≠ y2)
  | Sum.inl x, Sum.inr y => cross x y
  | Sum.inr y, Sum.inl x => cross x y

/-- Consecutive-adjacency predicate on a vertex list. -/
def IsWalk (cross : Nat → Nat → Bool) : List (Sum Nat Nat) → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => CoBipAdj cross u v = true ∧ IsWalk cross (v :: rest)

/-- Hamiltonian path predicate on co-bipartite graph `(A, B)` with `|A| = a, |B| = b`. -/
def IsHamPath (a b : Nat) (cross : Nat → Nat → Bool) (p : List (Sum Nat Nat)) : Prop :=
  p.Nodup ∧
  IsWalk cross p ∧
  p.length = a + b ∧
  ∀ u : Sum Nat Nat, u ∈ p →
    match u with
    | Sum.inl x => x < a
    | Sum.inr y => y < b

theorem isWalk_append (cross : Nat → Nat → Bool) {p q : List (Sum Nat Nat)}
    (hp : IsWalk cross p) (hq : IsWalk cross q)
    (hlink : ∀ u v, p.getLast? = some u → q.head? = some v → CoBipAdj cross u v = true) :
    IsWalk cross (p ++ q) := by
  induction p with
  | nil => simpa using hq
  | cons x rest ih =>
      cases rest with
      | nil =>
          cases q with
          | nil => exact hp
          | cons y qrest => exact ⟨hlink x y rfl rfl, hq⟩
      | cons y rest2 =>
          exact ⟨hp.1, ih hp.2 hlink⟩

theorem clique_inl_isWalk (cross : Nat → Nat → Bool) (xs : List Nat) (hnd : xs.Nodup) :
    IsWalk cross (xs.map (Sum.inl : Nat → Sum Nat Nat)) := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
      have ⟨hxn, hnd_r⟩ := List.nodup_cons.mp hnd
      cases rest with
      | nil => trivial
      | cons y rest2 =>
          exact ⟨decide_eq_true (fun h => hxn (by simp [h])), ih hnd_r⟩

theorem clique_inr_isWalk (cross : Nat → Nat → Bool) (ys : List Nat) (hnd : ys.Nodup) :
    IsWalk cross (ys.map (Sum.inr : Nat → Sum Nat Nat)) := by
  induction ys with
  | nil => trivial
  | cons y rest ih =>
      have ⟨hyn, hnd_r⟩ := List.nodup_cons.mp hnd
      cases rest with
      | nil => trivial
      | cons z rest2 =>
          exact ⟨decide_eq_true (fun h => hyn (by simp [h])), ih hnd_r⟩

theorem filter_ne_length {n x : Nat} (hx : x < n) :
    ((List.range n).filter (fun z => decide (z ≠ x))).length = n - 1 := by
  have hbad : ∀ l : List Nat, l.Nodup →
      l.length = (l.filter (fun z => decide (z ≠ x))).length + (if x ∈ l then 1 else 0) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
        intro hnd
        have ⟨han, hnd_l⟩ := List.nodup_cons.mp hnd
        have ih' := ih hnd_l
        by_cases hax : a = x
        · subst a
          have h1 : (if x ∈ l then 1 else 0) = 0 := ite_eq_right han
          have h2 : (if x ∈ x :: l then 1 else 0) = 1 := ite_eq_left (by simp)
          rw [List.filter_cons_of_neg (p := fun z => decide (z ≠ x)) (by simp)]
          simp only [List.length_cons, h2]
          rw [h1] at ih'; omega
        · have h1 : (if x ∈ a :: l then 1 else 0) = (if x ∈ l then 1 else 0) := by
            simp [Ne.symm hax]
          rw [List.filter_cons_of_pos (p := fun z => decide (z ≠ x)) (decide_eq_true hax)]
          simp only [List.length_cons, h1]
          omega
  have h := hbad (List.range n) List.nodup_range
  rw [List.length_range, ite_eq_left (List.mem_range.mpr hx)] at h
  omega

/-- Every connected co-bipartite graph `(A, B)` has an explicit Hamiltonian path. -/
theorem cobipartite_has_ham_path (a b : Nat) (cross : Nat → Nat → Bool)
    (a0 b0 : Nat) (ha0 : a0 < a) (hb0 : b0 < b) (hedge : cross a0 b0 = true) :
    ∃ p : List (Sum Nat Nat), IsHamPath a b cross p := by
  let restA := (List.range a).filter (fun x => decide (x ≠ a0))
  let restB := (List.range b).filter (fun y => decide (y ≠ b0))
  let listA := restA ++ [a0]
  let listB := b0 :: restB
  let p := listA.map (Sum.inl : Nat → Sum Nat Nat) ++ listB.map (Sum.inr : Nat → Sum Nat Nat)
  have hA_nd : listA.Nodup := by
    refine List.nodup_append.mpr ⟨List.Pairwise.filter _ List.nodup_range, by simp, ?_⟩
    intro x hx y hy; simp at hy; subst y; intro heq; subst x
    exact of_decide_eq_true (List.mem_filter.mp hx).2 rfl
  have hB_nd : listB.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.Pairwise.filter _ List.nodup_range⟩
    intro hmem
    exact of_decide_eq_true (List.mem_filter.mp hmem).2 rfl
  have hA_len : listA.length = a := by
    have h : restA.length = a - 1 := filter_ne_length ha0
    simp only [listA, List.length_append, List.length_singleton, h]
    omega
  have hB_len : listB.length = b := by
    have h : restB.length = b - 1 := filter_ne_length hb0
    simp only [listB, List.length_cons, h]
    omega
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · -- Nodup
    have hmapA : (listA.map (Sum.inl : Nat → Sum Nat Nat)).Nodup :=
      List.Pairwise.map (Sum.inl : Nat → Sum Nat Nat)
        (fun _ _ h heq => h (Sum.inl.inj heq)) hA_nd
    have hmapB : (listB.map (Sum.inr : Nat → Sum Nat Nat)).Nodup :=
      List.Pairwise.map (Sum.inr : Nat → Sum Nat Nat)
        (fun _ _ h heq => h (Sum.inr.inj heq)) hB_nd
    refine List.nodup_append.mpr ⟨hmapA, hmapB, ?_⟩
    intro u hu v hv heq; subst v
    simp only [List.mem_map] at hu hv
    obtain ⟨_, _, rfl⟩ := hu
    obtain ⟨_, _, h⟩ := hv
    cases h
  · -- IsWalk
    have hwA := clique_inl_isWalk cross listA hA_nd
    have hwB := clique_inr_isWalk cross listB hB_nd
    have hlink : ∀ u v, (listA.map (Sum.inl : Nat → Sum Nat Nat)).getLast? = some u →
        (listB.map (Sum.inr : Nat → Sum Nat Nat)).head? = some v →
        CoBipAdj cross u v = true := by
      intro u v hu hv
      have hu' : (listA.map (Sum.inl : Nat → Sum Nat Nat)).getLast? = some (Sum.inl a0) := by
        simp [listA, List.map_append]
      have hv' : (listB.map (Sum.inr : Nat → Sum Nat Nat)).head? = some (Sum.inr b0) := by
        simp [listB]
      rw [hu'] at hu; rw [hv'] at hv
      cases hu; cases hv
      exact hedge
    exact isWalk_append cross hwA hwB hlink
  · -- length
    simp only [p, List.length_append, List.length_map, hA_len, hB_len]
  · -- valid vertices
    intro u hu
    simp only [p, List.mem_append, List.mem_map] at hu
    rcases hu with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · simp only [listA, List.mem_append, List.mem_singleton, restA, List.mem_filter] at hx
      rcases hx with ⟨hxm, _⟩ | rfl
      · exact List.mem_range.mp hxm
      · exact ha0
    · simp only [listB, List.mem_cons, restB, List.mem_filter] at hy
      rcases hy with rfl | ⟨hym, _⟩
      · exact hb0
      · exact List.mem_range.mp hym

#print axioms cobipartite_has_ham_path

end Wowii189CoBipartite
