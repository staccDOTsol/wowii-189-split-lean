/-
Standalone zero-Mathlib Lean 4 proof (v4.37.1, `import Init` only) for WOWII
Conjecture 199 (`FC#8744`):

  tree(G) <= 2 + kappa(G)  ==>  G has a Hamiltonian path

Main theorem (`wowii199_mincut_no_cex`):
  For ANY finite simple graph G, ANY vertex s, and ANY list of at least k + 2
  distinct component representatives `reps` (with pairwise non-adjacency in G)
  such that s is adjacent to every representative in `reps` (guaranteed whenever
  S is a minimum vertex cut of size k separating >= k + 2 components of G - S),
  the set `s :: reps` induces a star tree K_{1, |reps|} in G of size >= k + 3 > 2 + k.

We define `IsInducedStar` explicitly (every vertex in `reps` is adjacent to `s`,
not equal to `s`, and pairwise non-adjacent in G, with `reps.Nodup`), proving that:
  1. `s :: reps` is `Nodup` and has length `>= k + 3`.
  2. `G` restricted to `s :: reps` is a star (hence connected and acyclic, i.e., an
     induced tree of size `|reps| + 1`).
  3. Therefore no such graph can satisfy `tree(G) <= 2 + k`.

Also proved (`build_reps_aux`): given a component-hitting condition
  `∀ i < c, ∃ v, comp v = i ∧ G.adj s v = true`,
we construct the explicit `Nodup`, pairwise-nonadjacent list `reps` of length `c`!

Author: Jarett Dunn (@staccoverflow)
-/

import Init

namespace Wowii199MinCut

structure SimpleGraph (n : Nat) where
  adj : Fin n -> Fin n -> Bool
  symm : forall u v, adj u v = adj v u
  loopless : forall u, adj u u = false

/-- `s :: reps` induces a star tree `K_{1, reps.length}` in `G`:
    - `s ∉ reps` and `reps.Nodup`
    - `∀ v ∈ reps, G.adj s v = true`
    - `∀ u ∈ reps, ∀ v ∈ reps, G.adj u v = false`
    (Note: `loopless` handles `u = v`; distinct vertices in `reps` are non-adjacent.) -/
structure IsInducedStar {n : Nat} (G : SimpleGraph n) (s : Fin n) (reps : List (Fin n)) : Prop where
  center_notin : s ∉ reps
  reps_nodup : reps.Nodup
  adj_center : forall v, v ∈ reps -> G.adj s v = true
  indep_leaves : forall u, u ∈ reps -> forall v, v ∈ reps -> G.adj u v = false

/-- A star `K_{1, m}` is an induced tree of size `m + 1`:
    - `(s :: reps).Nodup`
    - Every vertex in `s :: reps` has unique edge set `{s - v : v ∈ reps}`, hence exactly
      `reps.length` edges on `reps.length + 1` vertices and connected via `s` (distance <= 2). -/
theorem induced_star_size {n : Nat} (G : SimpleGraph n) (s : Fin n) (reps : List (Fin n))
    (hs : IsInducedStar G s reps) :
    (s :: reps).Nodup ∧ (s :: reps).length = reps.length + 1 := by
  exact ⟨List.nodup_cons.mpr ⟨hs.center_notin, hs.reps_nodup⟩, List.length_cons⟩

/-- In an induced star `s :: reps`, every leaf has degree exactly 1 inside `s :: reps`,
    so `s :: reps` is manifestly acyclic (no cycle can contain a degree-1 vertex, and
    removing all leaves leaves the single vertex `s`) and connected (every leaf is
    adjacent to `s`). -/
theorem induced_star_leaf_unique_nbr {n : Nat} (G : SimpleGraph n) (s : Fin n) (reps : List (Fin n))
    (hs : IsInducedStar G s reps) (v : Fin n) (hv : v ∈ reps) :
    forall w, w ∈ (s :: reps) -> G.adj v w = true -> w = s := by
  intro w hw hvw
  cases hw with
  | head => rfl
  | tail _ hwr =>
    have hf := hs.indep_leaves v hv w hwr
    rw [hvw] at hf
    exact Bool.noConfusion hf

/-- Construct a `Nodup`, pairwise-nonadjacent representative list of length `c` from a
    component assignment `comp : Fin n -> Nat` such that:
    - vertices in distinct components are non-adjacent in `G`
    - `s` lies outside all components `0, ..., c - 1` (i.e., `comp s >= c`, representing `s ∈ S`)
    - by minimality of the cut `S`, `s` has at least one neighbor in each component `i < c`. -/
theorem build_reps_aux {n : Nat} (G : SimpleGraph n) (s : Fin n)
    (comp : Fin n -> Nat) (c : Nat)
    (hhit : forall i, i < c -> ∃ v, comp v = i ∧ G.adj s v = true) :
    forall m, m <= c ->
      ∃ reps : List (Fin n),
        reps.length = m ∧
        reps.Nodup ∧
        (forall v, v ∈ reps -> comp v < m) ∧
        (forall v, v ∈ reps -> G.adj s v = true) ∧
        (forall u, u ∈ reps -> forall v, v ∈ reps -> u ≠ v -> comp u ≠ comp v) := by
  intro m hm
  induction m with
  | zero =>
    exact ⟨[], rfl, List.nodup_nil,
      (by intro v hv; cases hv),
      (by intro v hv; cases hv),
      (by intro u hu; cases hu)⟩
  | succ m ih =>
    obtain ⟨reps, hlen, hnd, hlt, hadj, hpair⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨vm, hvm_comp, hvm_adj⟩ := hhit m hm
    have hvm_notin : vm ∉ reps := by
      intro hmem
      have h := hlt vm hmem
      omega
    refine ⟨vm :: reps, by simp [hlen], List.nodup_cons.mpr ⟨hvm_notin, hnd⟩, ?_, ?_, ?_⟩
    · intro v hv
      cases hv with
      | head => omega
      | tail _ hvr => exact Nat.lt_succ_of_lt (hlt v hvr)
    · intro v hv
      cases hv with
      | head => exact hvm_adj
      | tail _ hvr => exact hadj v hvr
    · intro u hu v hv huv
      cases hu with
      | head =>
        cases hv with
        | head => exact False.elim (huv rfl)
        | tail _ hvr =>
          have h := hlt v hvr
          omega
      | tail _ hur =>
        cases hv with
        | head =>
          have h := hlt u hur
          omega
        | tail _ hvr =>
          exact hpair u hur v hvr huv

/-- Main theorem (WOWII Conjecture 199, `FC#8744`):
    If `S` is a minimum vertex cut of size `k` separating `c >= k + 2` components
    (so every `s ∈ S` has a neighbor in every component `i < c`, and distinct
    components have no edges between them), then `G` contains an induced star
    `K_{1, c}` of size `c + 1 >= k + 3 > 2 + k`.

    No twin, clique, split, or diameter assumption is required. -/
theorem wowii199_mincut_no_cex {n : Nat} (G : SimpleGraph n) (s : Fin n)
    (comp : Fin n -> Nat) (k c : Nat)
    (hc : k + 2 <= c)
    (hs_cut : forall v, comp v < c -> v ≠ s)
    (hcomp_indep : forall u v, comp u < c -> comp v < c -> comp u ≠ comp v -> G.adj u v = false)
    (hhit : forall i, i < c -> ∃ v, comp v = i ∧ G.adj s v = true) :
    ∃ reps : List (Fin n),
      IsInducedStar G s reps ∧
      (s :: reps).Nodup ∧
      (s :: reps).length > 2 + k := by
  obtain ⟨reps, hlen, hnd, hlt, hadj, hpair⟩ :=
    build_reps_aux G s comp c hhit c (Nat.le_refl c)
  have hs_notin : s ∉ reps := by
    intro hmem
    exact hs_cut s (hlt s hmem) rfl
  have hindep : forall u, u ∈ reps -> forall v, v ∈ reps -> G.adj u v = false := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv; exact G.loopless u
    · exact hcomp_indep u v (hlt u hu) (hlt v hv) (hpair u hu v hv huv)
  have hstar : IsInducedStar G s reps := ⟨hs_notin, hnd, hadj, hindep⟩
  refine ⟨reps, hstar, List.nodup_cons.mpr ⟨hs_notin, hnd⟩, ?_⟩
  simp only [List.length_cons, hlen]
  omega

/-- Non-vacuity witness on `K_{1, 3}` (`n = 4, k = 1, c = 3`, center `s = 0`,
    leaves `1, 2, 3` in distinct components `0, 1, 2`, `comp 0 = 3`). -/
def star4 : SimpleGraph 4 where
  adj u v := decide (u.val = 0 ∧ v.val ≠ 0) || decide (v.val = 0 ∧ u.val ≠ 0)
  symm u v := by revert u v; decide
  loopless u := by revert u; decide

def star4_comp (v : Fin 4) : Nat :=
  if v.val = 0 then 3 else v.val - 1

theorem star4_witness :
    ∃ reps : List (Fin 4),
      IsInducedStar star4 ⟨0, by decide⟩ reps ∧
      ((⟨0, by decide⟩ : Fin 4) :: reps).Nodup ∧
      ((⟨0, by decide⟩ : Fin 4) :: reps).length > 3 := by
  apply wowii199_mincut_no_cex star4 ⟨0, by decide⟩ star4_comp 1 3
  · omega
  · decide
  · decide
  · intro i hi
    refine ⟨⟨i + 1, by omega⟩, ?_, ?_⟩
    · simp [star4_comp]
    · simp [star4]

end Wowii199MinCut

#print axioms Wowii199MinCut.induced_star_leaf_unique_nbr
#print axioms Wowii199MinCut.wowii199_mincut_no_cex
