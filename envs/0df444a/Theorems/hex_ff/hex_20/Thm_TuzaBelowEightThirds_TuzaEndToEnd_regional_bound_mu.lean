-- Prove2me | Theorems.hex_ff.hex_20.Thm_TuzaBelowEightThirds_TuzaEndToEnd_regional_bound_mu
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.regional_bound_mu
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:56:42.426915+00:00
-- url     : https://prove2.me/theorems/ff200485-c7c6-5cd1-9f93-76f463b8c15c
-- title:
--   Strengthened regional cover bound with auxiliary bipartite matching bonus
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$ and source set $Q = Q(O, P)$. For any matching $M$ in the auxiliary bipartite relation $\mathrm{auxBipRel}(G, O, A, P)$ between untouched paired roots and outside-$E_{\mathrm{init}}$ red edges,
--
--   $$
--   \tau(G) + |A| + |\mathrm{touchedPairedRoots}(O, A, Q)| + |M| \le 3|O|.
--   $$
--
--   Setting $\mu = |M|$ for a maximum matching yields the strengthened regional bound $\tau(G) \le 3k - a - u - \mu$ that pays for the $4\mu$ ordinary boundary rule weight in Proposition A.2.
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
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.regional_bound_mu [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {M : Finset (Finset V × Sym2 V)}
    (hM : IsBipMatching (auxBipRel G lt.O lt.A lt.P) M) :
    tau G + lt.A.card + (touchedPairedRoots lt.O lt.A (Q lt.O lt.P)).card + M.card ≤
      3 * lt.O.card := by sorry
