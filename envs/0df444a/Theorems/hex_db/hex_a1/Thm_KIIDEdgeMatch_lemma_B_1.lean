-- Prove2me | Theorems.hex_db.hex_a1.Thm_KIIDEdgeMatch_lemma_B_1
-- name    : KIIDEdgeMatch.lemma_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:35.37621+00:00
-- url     : https://prove2.me/theorems/dba1f007-5830-5bec-bdb9-970953c2ca53
-- title:
--   Lemma B.1 — |M(K, X, ∅)| ≥ |M(K, ∅, X)|
-- statement:
--   **Lemma B.1.** For every sequence of edges $K$ and every set of vertices $X\subseteq V$, $|M(K,X,\emptyset)| \ge |M(K,\emptyset,X)|$, where $M(K,X,Y)$ runs Greedy on $K$ with the vertices of $X$ labelled matched at the start and then deletes the accepted edges with at least one endpoint in $Y$.
--
--   Differences from the source: none.
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, Lemma B.1, p. 23 (PDF 24)

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation

namespace KIIDEdgeMatch

open Classical

/-- **Lemma B.1** (arXiv:2606.16537v1, p. 23, PDF 24): for every sequence of edges `K` and every set
of vertices `X ⊆ V`, `|M(K, X, ∅)| ≥ |M(K, ∅, X)|`, where `M(K, X, Y)` runs Greedy on `K` with `X`
labelled matched at the start and then deletes the accepted edges with an endpoint in `Y`. -/
theorem lemma_B_1 {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E) (K : List E)
    (X : Set V) : (G.auxMatching K ∅ X).card ≤ (G.auxMatching K X ∅).card := by sorry

end KIIDEdgeMatch
