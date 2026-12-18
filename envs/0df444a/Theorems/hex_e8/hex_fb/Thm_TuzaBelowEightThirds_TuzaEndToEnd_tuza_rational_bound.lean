-- Prove2me | Theorems.hex_e8.hex_fb.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tuza_rational_bound
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.tuza_rational_bound
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:59:51.85597+00:00
-- url     : https://prove2.me/theorems/e8fb27b5-627a-50d3-9a9e-b4eb95e488c3
-- title:
--   Rational Form of Theorem 1.1 and the Explicit $8/3 - 1/619$ Saving
-- statement:
--   Let $G$ be any finite simple undirected graph on a finite vertex type $V$ (with decidable equality and adjacency). Viewing $\tau(G)$, $c_\Delta(G)$, and $\nu(G)$ in $\mathbb{Q}$, both the cluster-strengthened bound and the explicit ratio bound below $8/3$ hold:
--
--   $$\tau(G) + \frac{70}{1857}\,c_\Delta(G) \le \frac{4949}{1857}\,\nu(G) \qquad \text{and} \qquad \tau(G) \le \left(\frac{8}{3} - \frac{1}{619}\right)\nu(G).$$
--
--   This theorem casts the integer inequality of Theorem 1.1 into exact rational form, displaying the uniform linear saving of $1/619$ per packed triangle below $8/3$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Theorem 1.1 (Section 1) / TuzaMain.lean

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
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Std
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.tuza_rational_bound (G : SimpleGraph V) [DecidableRel G.Adj] :
    (tau G : ℚ) + (70 / 1857 : ℚ) * (cDelta G : ℚ) ≤ (4949 / 1857 : ℚ) * (nu G : ℚ) ∧
    (tau G : ℚ) ≤ (8 / 3 - 1 / 619 : ℚ) * (nu G : ℚ) := by sorry
