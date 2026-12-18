-- Prove2me | Theorems.hex_dd.hex_96.Thm_TuzaBelowEightThirds_TuzaEndToEnd_nu_eq_sum_compGraph
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.nu_eq_sum_compGraph
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:55:25.505697+00:00
-- url     : https://prove2.me/theorems/dd96252d-8143-56c6-a467-4c462e0ff590
-- title:
--   Exact Additivity of the Triangle Packing Number Across Triangle Clusters
-- statement:
--   Let $G$ be a simple undirected graph on a finite vertex type $V$ (with decidable equality and adjacency). Let $C$ range over the connected components of the triangle edge-intersection graph `triInterGraph G`, with spanning cluster subgraphs $G_C = \mathrm{compGraph}(G, C)$. Then the maximum triangle packing number splits additively across clusters:
--
--   $$\nu(G) = \sum_{C} \nu\bigl(\mathrm{compGraph}(G, C)\bigr).$$
--
--   Together with the companion additivity identity for $\tau(G)$ proved inside `cluster_lift`, this decomposition reduces global triangle-cluster inequalities to single nonempty clusters and also yields $c_\Delta(G) \le \nu(G)$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 7 / TuzaCore.lean

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]
variable [Fintype V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.nu_eq_sum_compGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    nu G = ∑ C : (triInterGraph G).ConnectedComponent, nu (compGraph G C) := by sorry
