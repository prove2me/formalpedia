-- Prove2me | Theorems.hex_eb.hex_cc.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tuza_bootstrapped_rational_bound
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.tuza_bootstrapped_rational_bound
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:59:31.847044+00:00
-- url     : https://prove2.me/theorems/ebccd1e8-ce50-5655-8b92-da34b8e14b1b
-- title:
--   Rational Form of the One-Step Bootstrapped Bound (Corollary 1.2)
-- statement:
--   Let $G$ be any finite simple undirected graph on a finite vertex type $V$ (with decidable equality and adjacency). Casting $\tau(G)$, $c_\Delta(G)$, and $\nu(G)$ into $\mathbb{Q}$, both the bootstrapped cluster bound and ratio bound hold:
--
--   $$\tau(G) + \frac{43315}{1149087}\,c_\Delta(G) \le \frac{3062375}{1149087}\,\nu(G) \qquad \text{and} \qquad \tau(G) \le \frac{3062375}{1149087}\,\nu(G).$$
--
--   This rational formulation of Corollary 1.2 supplies the direct input for comparing the bootstrapped upper bound against Theorem 1.1 in `tuza_bootstrapped_strictly_dominates_4949`.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Corollary 1.2 (Section 1) / TuzaMain.lean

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

theorem TuzaBelowEightThirds.TuzaEndToEnd.tuza_bootstrapped_rational_bound (G : SimpleGraph V) [DecidableRel G.Adj] :
    (tau G : ℚ) + (43315 / 1149087 : ℚ) * (cDelta G : ℚ) ≤
      (3062375 / 1149087 : ℚ) * (nu G : ℚ) ∧
    (tau G : ℚ) ≤ (3062375 / 1149087 : ℚ) * (nu G : ℚ) := by sorry
