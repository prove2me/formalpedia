-- Prove2me | solution 1 for Catalog.Combinatorics.BipartiteExtremalTrees.card_edgeFinset_twoStars
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T21:39:09.862973+00:00
-- url     : https://prove2.me/submissions/c7fce37a-3311-476a-af95-4c7dcf7eda45

-- Sol generated from Combinatorics/BipartiteExtremalTreesFixedParts.lean
import Mathlib
import Definitions.hex_73.hex_59.Def_Combinatorics_BipartiteExtremalTrees
import Definitions.hex_72.hex_e4.Def_Combinatorics_BipartiteExtremalTreesFixedParts
import Theorems.hex_99.hex_a2.Thm_Catalog_Combinatorics_BipartiteExtremalTrees_twoStars_degree_left
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The fixed-part bipartite extremal number of `P₄`

This file continues `Catalog/Combinatorics/BipartiteExtremalTrees.lean`, where the order-only
value `exBip n P₄ = n - 1` (`exBip_pathGraph_four`) was determined.  Here we settle the
**fixed-part** problem for `P₄` completely:

* `pathGraph_four_free_iff_forall_degree_one`: a graph is `P₄`-free **iff** every edge has an
  endpoint of degree one.  (The `→` direction of the bipartite version was
  `exists_degree_one_endpoint`; the `←` direction, proved here, needs no bipartiteness and is
  what turns the criterion into a tool for building extremal graphs.)
* `twoStars`: the disjoint union of a star centred in the left part and a star centred in the
  right part, the extremal construction.
* `exBipParts_pathGraph_four`: `exBipParts m n P₄ = m + n - 2` whenever `2 ≤ m` and `2 ≤ n`.
* `exBipParts_pathGraph_four_formula`: the complete answer for all `m, n`, namely
  `exBipParts m n P₄ = if min m n ≤ 1 then m * n else m + n - 2`.
* `exBip_pathGraph_four_eq_sup`: consistency with the decomposition theorem — maximising
  `m + (n - m) - 2` over the splittings of `n` returns exactly `n - 1`, the order-only value,
  the maximum being attained at the *unbalanced* splitting `m = 1`.

The last point is a genuinely informative phenomenon: for `P₄` the fixed-part optimum
`m + n - 2` is *smaller* than the order-only optimum for every balanced splitting, and the
order-only extremal graph is forced to be maximally unbalanced (a single star).
-/

open Catalog.Combinatorics.BipartiteExtremalTrees

open Finset Fintype SimpleGraph

/-! ### A degree characterisation of `P₄`-freeness -/



/-! ### The extremal construction: two disjoint stars -/








/-! ### The exact fixed-part value -/






/-! ### Consistency with the decomposition theorem -/



/-! ### Hosts too small to contain the forbidden graph

When the host has fewer vertices than `T`, no copy of `T` can occur, so the extremal number
degenerates to the maximum number of edges of a bipartite graph.  This regime is what makes the
`P₄` answer `n - 1` genuinely special: it fails already for `P₅` at `n = 4`. -/

variable {W : Type*} {T : SimpleGraph W}








open Catalog.Combinatorics.BipartiteExtremalTrees in
theorem solution{m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    #(twoStars m n).edgeFinset = m + n - 2 := by
  classical
  set L : Finset (Fin m ⊕ Fin n) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ with hLdef
  set R : Finset (Fin m ⊕ Fin n) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ with hRdef
  have hbw : (twoStars m n).IsBipartiteWith (L : Set (Fin m ⊕ Fin n))
      (R : Set (Fin m ⊕ Fin n)) := by
    constructor
    · rw [Set.disjoint_left]
      rintro (v | v) <;> simp [hLdef, hRdef]
    · rintro (v | v) (w | w) hadj <;> simp_all [twoStars]
  rw [← isBipartiteWith_sum_degrees_eq_card_edges hbw, hLdef, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, twoStars_degree_left hn]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have h1 : #(univ.filter fun i : Fin m => i.val = 0) = 1 := by
    rw [show (univ.filter fun i : Fin m => i.val = 0) = {(⟨0, hm⟩ : Fin m)} by
      ext i; simp [Fin.ext_iff]]
    simp
  have h2 : #(univ.filter fun i : Fin m => ¬ i.val = 0) = m - 1 := by
    rw [show (univ.filter fun i : Fin m => ¬ i.val = 0) = univ.erase (⟨0, hm⟩ : Fin m) by
      ext i; simp [Fin.ext_iff]]
    rw [Finset.card_erase_of_mem (mem_univ _)]
    simp
  rw [h1, h2]
  simp only [smul_eq_mul, mul_one, one_mul]
  omega
