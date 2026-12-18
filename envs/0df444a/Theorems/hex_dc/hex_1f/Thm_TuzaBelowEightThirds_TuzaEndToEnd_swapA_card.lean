-- Prove2me | Theorems.hex_dc.hex_1f.Thm_TuzaBelowEightThirds_TuzaEndToEnd_swapA_card
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.swapA_card
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:59:14.522272+00:00
-- url     : https://prove2.me/theorems/dc1f3e80-b6e4-5fac-a0aa-05424786a389
-- title:
--   Position swapping preserves the cardinality of the outer-page family A
-- statement:
--   Let $G = (V, E)$ be a simple graph, let $O$ be a triangle packing in $G$, let $A$ be a finite family of 1-blue triangles relative to $O$, and let $S \subseteq \mathrm{pairedRoots}(O, A)$. Then the swapped outer-page family $\mathrm{swapA}(O, A, S) = (A \setminus \mathrm{outerPageOf}(O, A)[S]) \cup S$ has the same cardinality as $A$:
--
--   $$
--   |\mathrm{swapA}(O, A, S)| = |A|.
--   $$
--
--   This complements `swapO_card` to verify that swapping any subset of paired positions keeps the lexicographic pair $(|O|, |A|)$ invariant.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix A (TuzaAppendixA.lean)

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
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.swapA_card {G : SimpleGraph V} {O A S : Finset (Finset V)}
    (hO : IsTrianglePacking G O) (hAb : ∀ T ∈ A, blueCount O T = 1)
    (hS : S ⊆ pairedRoots O A) :
    (swapA O A S).card = A.card := by sorry
