-- Prove2me | Theorems.hex_e1.hex_d2.Thm_LefebvreLemmas_graph_indep_set_degree_sum_le_edges
-- name    : LefebvreLemmas.graph_indep_set_degree_sum_le_edges
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:42.92048+00:00
-- url     : https://prove2.me/theorems/e1d266c0-b0e3-5d6b-b95d-d0e2f0cdc87a
-- title:
--   Indep set degree sum le edges
-- statement:
--   Let $G$ be a finite simple graph and $S \subseteq V(G)$ an independent set. Then $\sum_{v \in S} \deg(v) \le |E(G)|$.
--
--   (Each edge has at most one endpoint in $S$, so the edge sets incident to the vertices of $S$ are pairwise disjoint.) In particular $\alpha(G)\,\delta(G) \le |E(G)|$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (double counting)

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Degrees of an independent set.** In a finite simple graph, the degrees of the vertices of an
independent set `S` sum to at most the number of edges (distinct vertices of `S` have disjoint
sets of incident edges). In particular `α(G) · δ(G) ≤ |E(G)|`. -/
theorem graph_indep_set_degree_sum_le_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    ∑ v ∈ S, G.degree v ≤ G.edgeFinset.card := by
  sorry

end LefebvreLemmas
