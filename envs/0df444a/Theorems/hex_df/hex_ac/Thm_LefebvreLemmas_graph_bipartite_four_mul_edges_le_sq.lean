-- Prove2me | Theorems.hex_df.hex_ac.Thm_LefebvreLemmas_graph_bipartite_four_mul_edges_le_sq
-- name    : LefebvreLemmas.graph_bipartite_four_mul_edges_le_sq
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:28:45.553482+00:00
-- url     : https://prove2.me/theorems/dfacb7e1-4ca2-574d-957d-bb135c64c357
-- title:
--   Bipartite four mul edges le sq
-- statement:
--   Let $G$ be a finite bipartite graph on $n$ vertices with parts $S$ and $T$. Then $|E(G)| \le |S|\,|T|$, and hence $|E(G)| \le \dfrac{n^2}{4}$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (each vertex of S has at most |T| neighbours; AM-GM)

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Edges of a bipartite graph.** A finite bipartite graph with parts `s` and `t` has at most
`|s| · |t|` edges, hence at most `n² / 4` edges. -/
theorem graph_bipartite_four_mul_edges_le_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s t : Finset V} (h : G.IsBipartiteWith ↑s ↑t) :
    G.edgeFinset.card ≤ s.card * t.card ∧ 4 * G.edgeFinset.card ≤ Fintype.card V ^ 2 := by
  sorry

end LefebvreLemmas
