-- Prove2me | Theorems.hex_eb.hex_fb.Thm_TuzaBelowEightThirds_TuzaEndToEnd_centralGroupRules4_weight
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.centralGroupRules4_weight
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:52:32.472037+00:00
-- url     : https://prove2.me/theorems/ebfbf16c-9ea0-52e8-b135-94b72b755863
-- title:
--   Weight-6 Bound for Central Contact Rules on Four Selected Pages
-- statement:
--   Let $g$ be a greedy page group in a lexicographically optimal three-packing $(O, A, P)$ of $G = (V, E)$, and let $q_0, q_1, q_2, q_3 \in g.\mathrm{sources}$ be four sources in $g$. Writing $\mathrm{count}(r)$ for the number of vertex two-colorings $c : V \to \{0, 1\}$ on which rule $r$ fires, the central contact rule list $\mathcal{R}_c^{(4)} = \mathrm{centralGroupRules4}(g; q_0, q_1, q_2, q_3)$ satisfies
--
--   $$
--   8 \sum_{r \in \mathcal{R}_c^{(4)}} \mathrm{count}(r) \le 6 \cdot 2^{|V|}.
--   $$
--
--   Combining this central cost of at most $6$ with at most $16$ for the four selected noncentral/private rules and $8(\delta - 4)$ for unselected pages yields the $8\delta - 10$ budget for every group of size $\delta \ge 4$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 3.2, Proposition 3.5 (TuzaSection34.lean)

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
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
import Std
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Definitions.hex_37.hex_ef.Def_TuzaBelowEightThirds_TuzaSection34_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.centralGroupRules4_weight [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {g : PageGroup V} (hg : g ∈ greedyGroups lt)
    (q0 q1 q2 q3 : Finset V)
    (hq0 : q0 ∈ g.sources) (hq1 : q1 ∈ g.sources)
    (hq2 : q2 ∈ g.sources) (hq3 : q3 ∈ g.sources) :
    8 * ((centralGroupRules4 lt hg q0 q1 q2 q3 hq0 hq1 hq2 hq3).map ruleCount).sum ≤
      6 * 2 ^ Fintype.card V := by sorry
