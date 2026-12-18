-- Prove2me | Theorems.hex_eb.hex_87.Thm_TuzaBelowEightThirds_TuzaEndToEnd_y_eq_lam_add_M24_add_M3
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.y_eq_lam_add_M24_add_M3
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T21:00:32.130172+00:00
-- url     : https://prove2.me/theorems/eb875e22-af38-5233-a72f-84cf33816ca7
-- title:
--   Exact partition of greedy page groups into singleton, size-2-or-at-least-4, and size-3 classes
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, and let $\mathrm{greedyGroups}(\mathrm{lt})$ be the ordered list of greedy page groups partitioning the single sources $\mathrm{singleSources}(\mathrm{lt})$. Writing $\mathrm{singletonGroups}(\mathrm{lt})$, $\mathrm{size24Groups}(\mathrm{lt})$, and $\mathrm{size3Groups}(\mathrm{lt})$ for the filtered sublists of groups with source counts $|g| = 1$, $|g| \in \{2\} \cup [4, \infty)$, and $|g| = 3$, respectively,
--
--   $$
--   |\mathrm{greedyGroups}(\mathrm{lt})| = |\mathrm{singletonGroups}(\mathrm{lt})| + |\mathrm{size24Groups}(\mathrm{lt})| + |\mathrm{size3Groups}(\mathrm{lt})|.
--   $$
--
--   Separating size-3 groups from size-2 and size-$\ge 4$ groups ($y = \lambda + M_{24} + M_3$) is essential to the refined contact-weight accounting that pushes the ratio strictly below $8/3$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix B (TuzaAppendixB.lean)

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
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.y_eq_lam_add_M24_add_M3 {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) :
    (greedyGroups lt).length =
      (singletonGroups lt).length + (size24Groups lt).length + (size3Groups lt).length := by sorry
