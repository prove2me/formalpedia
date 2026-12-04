-- Prove2me | Theorems.hex_fd.hex_a3.Thm_LefebvreLemmas_graph_indep_clique_card_add_le
-- name    : LefebvreLemmas.graph_indep_clique_card_add_le
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:42.598595+00:00
-- url     : https://prove2.me/theorems/fda39f59-d464-584e-8dbe-5c44908fd6dc
-- title:
--   Indep clique card add le
-- statement:
--   Let $G$ be a finite simple graph on $n$ vertices, $S$ an independent set and $K$ a clique of $G$. Then $|S \cap K| \le 1$ and $|S| + |K| \le n + 1$. In particular $\alpha(G) + \omega(G) \le n + 1$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **An independent set and a clique meet in at most one vertex.** Consequently
`|S| + |K| ≤ n + 1`, and `α(G) + ω(G) ≤ n + 1`. -/
theorem graph_indep_clique_card_add_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {S K : Finset V}
    (hS : G.IsIndepSet (S : Set V)) (hK : G.IsClique (K : Set V)) :
    (S ∩ K).card ≤ 1 ∧ S.card + K.card ≤ Fintype.card V + 1 := by
  sorry

end LefebvreLemmas
