-- Prove2me | Theorems.hex_e2.hex_d3.Thm_ChenCapacityTerminals_Exact_Arb_assignment_cut_minimization
-- name    : ChenCapacityTerminals.Exact.Arb.assignment_cut_minimization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:49:01.1969+00:00
-- url     : https://prove2.me/theorems/e2d38ed8-ae36-4cc9-9fc7-bb37ae3f6b5a
-- title:
--   Corollary 5.1: optimal edge-vertex placement gives cut $c(E)-c(E[U])+q|U|$
-- statement:
--   This is the cut analysis of the fixed-pair feasibility network in the proof of Corollary 5.1 (weighted arboricity).
--
--   The network has a source $s$, one edge-vertex per edge record $e$ (endpoints $p_1(e),p_2(e)$, weight $c(e)\ge0$), the original vertices, and a sink. Its arcs are:
--
--   - $s\to e$ of capacity $c(e)$;
--   - $e\to p_1(e)$ and $e\to p_2(e)$ of capacity $K$, where $K\ge c(e)$ for every edge (the paper takes $K>c(E)$);
--   - $x\to$ sink of capacity $q$ for every original vertex $x$.
--
--   Fix the set $U$ of original vertices on the source side, and let $W$ be the set of edge-vertices on the source side. The cut value is
--   $$\mathrm{cut}(W)=\sum_{e\notin W}c(e)+\sum_{e\in W}K\bigl([p_1(e)\notin U]+[p_2(e)\notin U]\bigr)+q|U| .$$
--   Let $W^*$ be the set of edges with both endpoints in $U$, and let $c(E[U])$ be its total weight. Then:
--
--   1. $\mathrm{cut}(W^*)=c(E)-c(E[U])+q|U|$;
--   2. $\mathrm{cut}(W^*)\le\mathrm{cut}(W)$ for every $W$, so placing each edge-vertex on the source side precisely when both endpoints belong to $U$ minimizes the cut;
--   3. if some cut has value below $c(E)$ (so some source arc cannot be saturated), then $c(E[U])>q|U|$, and hence $\Gamma_f>q$ whenever $|U|\ge2$.
--
--   **Formalization Note.** `cut` and `Wstar` are local `let` definitions in the statement. The cut is written directly as the sum of the capacities of the arcs leaving the source side.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 5, proof of Corollary 5.1: 'If some source arc cannot be saturated, a cut in this network gives a vertex set U with c(E[U]) > q|U| ... Placing each edge-vertex on that side precisely when both endpoints belong to U minimizes the cut value, giving c(E) − c(E[U]) + q|U|.'

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Arb

open Finset in
theorem assignment_cut_minimization {V E : Type} [DecidableEq V] [DecidableEq E] (edges : Finset E)
    (p₁ p₂ : E → V) (c : E → ℝ) (hc : ∀ e ∈ edges, 0 ≤ c e) (K q : ℝ)
    (hK : ∀ e ∈ edges, c e ≤ K) (U : Finset V) :
    -- cut value of the source side {s} ∪ U ∪ W in the assignment network
    let cut : Finset E → ℝ := fun W =>
      (edges.sum fun e => if e ∈ W then 0 else c e) +
      (edges.sum fun e => if e ∈ W then
          ((if p₁ e ∈ U then 0 else K) + (if p₂ e ∈ U then 0 else K)) else 0) +
      q * U.card
    let Wstar : Finset E := edges.filter fun e => p₁ e ∈ U ∧ p₂ e ∈ U
    cut Wstar = (edges.sum c) - (edges.sum fun e => if p₁ e ∈ U ∧ p₂ e ∈ U then c e else 0) +
        q * U.card ∧
    (∀ W : Finset E, cut Wstar ≤ cut W) ∧
    (∀ W : Finset E, cut W < edges.sum c →
      q * U.card < edges.sum fun e => if p₁ e ∈ U ∧ p₂ e ∈ U then c e else 0) := by sorry

end ChenCapacityTerminals.Exact.Arb
