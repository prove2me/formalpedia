-- Prove2me | Theorems.hex_f3.hex_9b.Thm_LefebvreLemmas_graph_triangle_free_sum_degree_sq_le
-- name    : LefebvreLemmas.graph_triangle_free_sum_degree_sq_le
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:45.20649+00:00
-- url     : https://prove2.me/theorems/f39b8183-de2f-5e27-9d93-ca564b131247
-- title:
--   Triangle free sum degree sq le
-- statement:
--   Let $G$ be a triangle-free finite simple graph on $n$ vertices. Then
--   $$\sum_{v \in V} \deg(v)^2 \le n\,|E(G)|.$$
--   (Sum $\deg u + \deg v \le n$ over the edges $uv$; the left side becomes $\sum_v \deg(v)^2$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (the double-counting step of the Cauchy-Schwarz proof of Mantel's theorem; see M. Aigner and G. M. Ziegler, Proofs from THE BOOK, chapter on Turan's graph theorem)

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Degree squares in a triangle-free graph.** In a triangle-free finite simple graph on `n`
vertices, `∑_v (deg v)² ≤ n · |E(G)|`. -/
theorem graph_triangle_free_sum_degree_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) :
    ∑ v, G.degree v ^ 2 ≤ Fintype.card V * G.edgeFinset.card := by
  sorry

end LefebvreLemmas
