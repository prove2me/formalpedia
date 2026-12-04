-- Prove2me | Theorems.hex_ec.hex_d4.Thm_LefebvreLemmas_graph_tree_leaf_count
-- name    : LefebvreLemmas.graph_tree_leaf_count
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:42.53209+00:00
-- url     : https://prove2.me/theorems/ecd43a8d-1d26-5056-9f1e-8dcc75eb5818
-- title:
--   Tree leaf count
-- statement:
--   Let $T$ be a finite tree with $n \ge 2$ vertices and let $L$ be its number of leaves (vertices of degree $1$). Then
--   $$L = 2 + \sum_{v:\ \deg v \ge 2} (\deg v - 2).$$
--   Consequently $\deg(v) \le L$ for every vertex $v$: a tree with a vertex of degree $\Delta$ has at least $\Delta$ leaves.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (from the handshake lemma and |E(T)| = n - 1)

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Leaves of a finite tree.** In a finite tree with at least two vertices, the number `L` of
leaves (vertices of degree one) satisfies `L = 2 + ∑_{deg v ≥ 2} (deg v − 2)`. Consequently every
vertex degree is at most `L`: a tree with a vertex of degree `Δ` has at least `Δ` leaves. -/
theorem graph_tree_leaf_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    ((Finset.univ.filter (fun v => G.degree v = 1)).card : ℤ)
        = 2 + ∑ v ∈ Finset.univ.filter (fun v => 2 ≤ G.degree v), ((G.degree v : ℤ) - 2) ∧
      ∀ v, G.degree v ≤ (Finset.univ.filter (fun v => G.degree v = 1)).card := by
  sorry

end LefebvreLemmas
