-- Prove2me | Theorems.hex_fa.hex_ec.Thm_LefebvreLemmas_graph_common_neighbor_of_degree_sum
-- name    : LefebvreLemmas.graph_common_neighbor_of_degree_sum
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:28:47.056391+00:00
-- url     : https://prove2.me/theorems/faec3c34-4fcc-5e1c-8780-4f2af385122c
-- title:
--   Common neighbor of degree sum
-- statement:
--   Let $G$ be a finite simple graph on $n$ vertices and let $u \neq v$ be non-adjacent vertices with $\deg(u) + \deg(v) \ge n - 1$. Then $u$ and $v$ have a common neighbour: there is a vertex $w$ with $uw, wv \in E(G)$.
--
--   (Both neighbourhoods lie in $V \setminus \{u, v\}$, a set of $n - 2$ vertices, so they cannot be disjoint.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (Ore-type degree-sum counting)

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Ore-type common neighbour lemma.** In a finite simple graph on `n` vertices, two distinct
non-adjacent vertices `u, v` with `deg u + deg v ≥ n - 1` have a common neighbour. -/
theorem graph_common_neighbor_of_degree_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hadj : ¬ G.Adj u v)
    (hdeg : Fintype.card V - 1 ≤ G.degree u + G.degree v) :
    ∃ w, G.Adj u w ∧ G.Adj w v := by
  sorry

end LefebvreLemmas
