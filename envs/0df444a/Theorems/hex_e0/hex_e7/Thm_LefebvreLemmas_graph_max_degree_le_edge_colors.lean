-- Prove2me | Theorems.hex_e0.hex_e7.Thm_LefebvreLemmas_graph_max_degree_le_edge_colors
-- name    : LefebvreLemmas.graph_max_degree_le_edge_colors
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:42.165487+00:00
-- url     : https://prove2.me/theorems/e0e74efe-748d-54dc-8342-c3d3b1b48346
-- title:
--   Max degree le edge colors
-- statement:
--   Let $G$ be a finite simple graph and $c$ a colouring of its edges with colours from a finite set $A$ such that any two distinct edges sharing an endpoint receive different colours. Then $\Delta(G) \le |A|$; that is, the chromatic index satisfies $\chi'(G) \ge \Delta(G)$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (the trivial lower bound in Vizing's theorem, V. G. Vizing, On an estimate of the chromatic class of a p-graph, Diskret. Analiz 3 (1964), 25-30)

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Trivial lower bound for the chromatic index.** If the edges of a finite simple graph are
coloured from a finite palette `α` so that edges sharing an endpoint get distinct colours, then
`Δ(G) ≤ |α|`; that is, `χ'(G) ≥ Δ(G)`. -/
theorem graph_max_degree_le_edge_colors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} [Fintype α] (c : Sym2 V → α)
    (hc : ∀ u v w, v ≠ w → G.Adj u v → G.Adj u w → c s(u, v) ≠ c s(u, w)) :
    G.maxDegree ≤ Fintype.card α := by
  sorry

end LefebvreLemmas
