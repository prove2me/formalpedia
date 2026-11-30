-- Prove2me | Theorems.hex_e7.hex_ff.Thm_CollectiveTreeExploration_Async_Optimality_fork_count
-- name    : CollectiveTreeExploration.Async.Optimality.fork_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:27:47.97484+00:00
-- url     : https://prove2.me/theorems/e7ff30c7-a8ed-5b34-a64f-adbb868448cd
-- title:
--   Forks at heavy leaves: $\theta(\mathcal L-1)\le W\,\mathrm{Cost}(x)$
-- statement:
--   Let $W\in\mathbb N$, $\theta\in\mathbb R$, and let $x(\cdot)$ be a fractional tree traversal algorithm on well-formed instances of width at most $W$. Let $h$ be a well-formed instance of width at most $W$ whose underlying tree has $\mathcal L$ nodes, and assume that every leaf fork $(\ell_t,c_t)$ with $c_t\ge 1$ happens at a leaf with $x(t-1)_{\ell_t}>\theta$. Then
--   $$\theta\,(\mathcal L-1)\le W\cdot \mathrm{Cost}(x).$$
--
--   Indeed each fork creates at most $W$ new nodes and forces $x$ to move the mass sitting on the forked leaf. This is the counting step $\mathcal L\le w\mathcal L_z$, $2^{-w}\mathcal L_z\le \mathrm{Cost}(x)$ in the proof of Proposition 5.3.
-- source:
--   Cosson–Massoulié, 'Asynchronous Collective Tree Exploration: Communication Meets Randomness' (2025), §5.2, proof of Proposition 5.3, the inequalities $2^{-w}L_z\le\mathrm{Cost}(x)$ and $L\le wL_z$ (p. 11).

import Mathlib
import Definitions.hex_da.hex_d6.Def_CollectiveTreeExploration_Async_LB_Traversal

namespace CollectiveTreeExploration.Async.Optimality

open scoped BigOperators
open CollectiveTreeExploration.Async

/-- If every leaf fork of a width-`W` instance happens at a leaf where `x` has mass more than
`θ`, then `θ (L - 1) ≤ W · Cost(x)`, where `L` is the number of nodes of the instance. -/
theorem fork_count (W : ℕ) (θ : ℝ) (x : LB.FracAlg) (hx : LB.FeasibleW W x)
    (h : List LB.Update) (hh : LB.WellFormed h) (hW : LB.HasWidth W h)
    (hfork : ∀ (p : List LB.Update) (u : LB.Update), p ++ [u] <+: h → 1 ≤ u.2 → θ < x p u.1) :
    θ * ((LB.numNodes h : ℝ) - 1) ≤ (W : ℝ) * LB.cost x h := by sorry

end CollectiveTreeExploration.Async.Optimality
