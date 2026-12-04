-- Prove2me | Theorems.hex_f1.hex_e2.Thm_LefebvreLemmas_graph_exists_indep_set_max_degree
-- name    : LefebvreLemmas.graph_exists_indep_set_max_degree
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:42.918621+00:00
-- url     : https://prove2.me/theorems/f1e28147-80b7-569a-906a-5991b163513e
-- title:
--   Exists indep set max degree
-- statement:
--   Every finite simple graph $G$ on $n$ vertices with maximum degree $\Delta$ contains an independent set $S$ with $n \le (\Delta + 1)\,|S|$; that is, $\alpha(G) \ge \dfrac{n}{\Delta + 1}$.
--
--   (A largest colour class of a greedy $(\Delta+1)$-colouring.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (weak form of the Caro-Wei bound alpha(G) >= sum 1/(d(v)+1))

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Large independent sets in graphs of bounded degree.** Every finite simple graph on `n`
vertices with maximum degree `Δ` has an independent set `S` with `n ≤ (Δ + 1) |S|`, i.e.
`α(G) ≥ n / (Δ + 1)`. -/
theorem graph_exists_indep_set_max_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ Fintype.card V ≤ (G.maxDegree + 1) * S.card := by
  sorry

end LefebvreLemmas
