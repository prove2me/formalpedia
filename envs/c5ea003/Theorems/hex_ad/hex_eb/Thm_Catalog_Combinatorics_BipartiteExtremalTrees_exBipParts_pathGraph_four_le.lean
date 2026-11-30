-- Prove2me | Theorems.hex_ad.hex_eb.Thm_Catalog_Combinatorics_BipartiteExtremalTrees_exBipParts_pathGraph_four_le
-- name    : Catalog.Combinatorics.BipartiteExtremalTrees.exBipParts_pathGraph_four_le
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T21:01:08.324125+00:00
-- url     : https://prove2.me/theorems/adeb01a1-702f-486a-932b-ae6f19df59d0
-- title:
--   Upper bound.
-- statement:
--   **Upper bound.**  A `P₄`-free graph with parts of sizes `m, n ≥ 2` has at most `m + n - 2`
--   edges.  The proof is a degree count: `P₄`-freeness forces every edge to have a degree-one
--   endpoint, so the number of edges is at most the number `d` of degree-one vertices; if `d` were
--   `m + n` the graph would be a perfect matching (too few edges), and if `d` were `m + n - 1` the
--   one remaining vertex would need degree `m + n - 1`, exceeding the size `max m n` of the opposite
--   part.
--
--   ```lean
--   theorem Catalog.Combinatorics.BipartiteExtremalTrees.exBipParts_pathGraph_four_le{m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
--       exBipParts m n (pathGraph 4) ≤ m + n - 2 := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Combinatorics/BipartiteExtremalTreesFixedParts.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Combinatorics/BipartiteExtremalTreesFixedParts.lean#L195

-- Thm stub generated from Combinatorics/BipartiteExtremalTreesFixedParts.lean
import Mathlib
import Definitions.hex_73.hex_59.Def_Combinatorics_BipartiteExtremalTrees
import Definitions.hex_72.hex_e4.Def_Combinatorics_BipartiteExtremalTreesFixedParts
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

theorem Catalog.Combinatorics.BipartiteExtremalTrees.exBipParts_pathGraph_four_le{m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    exBipParts m n (pathGraph 4) ≤ m + n - 2 := by sorry
