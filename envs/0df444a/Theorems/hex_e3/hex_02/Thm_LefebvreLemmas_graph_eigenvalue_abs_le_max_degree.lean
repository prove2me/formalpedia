-- Prove2me | Theorems.hex_e3.hex_02.Thm_LefebvreLemmas_graph_eigenvalue_abs_le_max_degree
-- name    : LefebvreLemmas.graph_eigenvalue_abs_le_max_degree
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:42.659615+00:00
-- url     : https://prove2.me/theorems/e302456b-e2e3-5efe-9879-3d0742169d36
-- title:
--   Eigenvalue abs le max degree
-- statement:
--   Let $G$ be a finite simple graph with adjacency matrix $A$ and maximum degree $\Delta(G)$. If $Ax = \mu x$ for some nonzero $x \in \mathbb{R}^{V}$ and $\mu \in \mathbb{R}$, then $|\mu| \le \Delta(G)$.
--
--   (Take $u$ with $|x_u|$ maximal: $|\mu|\,|x_u| = \big|\sum_{w \sim u} x_w\big| \le \deg(u)\,|x_u|$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore (standard spectral bound |mu| <= Delta). Related platform results bound only the largest eigenvalue: SpectralBounds.le_maxDegree, AdjacencySpectrum.le_maxDegree.

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- **Adjacency eigenvalues are bounded by the maximum degree.** If `x ≠ 0` is a real eigenvector of
the adjacency matrix of a finite simple graph with eigenvalue `μ`, then `|μ| ≤ Δ(G)`. -/
theorem graph_eigenvalue_abs_le_max_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ} {x : V → ℝ} (hx : x ≠ 0)
    (h : (G.adjMatrix ℝ).mulVec x = μ • x) :
    |μ| ≤ G.maxDegree := by
  sorry

end LefebvreLemmas
