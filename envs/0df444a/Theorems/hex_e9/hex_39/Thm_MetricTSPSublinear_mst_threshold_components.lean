-- Prove2me | Theorems.hex_e9.hex_39.Thm_MetricTSPSublinear_mst_threshold_components
-- name    : MetricTSPSublinear.mst_threshold_components
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:20:28.448855+00:00
-- url     : https://prove2.me/theorems/e939810c-d342-50a7-afe6-059e9af13b06
-- title:
--   Claim 3.2: MST minimax paths, and the MST below a threshold has the same components
-- statement:
--   The minimum-spanning-tree facts behind the proof of **Claim 3.2** of Azarmehr–Behnezhad: "let $C_i$ denote the connected components w.r.t. edges of weight at most $w_{i-1}$. Then, it holds that $M=\sum_i(w_i-w_{i-1})(|C_i|-1)$." This identity uses that the MST restricted to its edges of weight below a threshold has the same components as the whole metric restricted to those edges.
--
--   **Setting.**
--
--   1. The vertex set is $\{0,\dots,m\}$, and $w$ is an arbitrary real weight on unordered pairs (the metric).
--   2. $T$ is a minimum spanning tree of the complete graph: $\sum_{e\in T}w(e)\le\sum_{e\in T'}w(e)$ for every spanning tree $T'$.
--
--   **Claim.**
--
--   1. (Minimax paths.) For all vertices $a,b$ there is a walk in $T$ from $a$ to $b$ all of whose edges satisfy $w(e)\le w(a,b)$.
--   2. (Threshold components.) For every threshold $t$: if $a$ and $b$ are connected using pairs of weight $<t$, then they are connected using edges of $T$ of weight $<t$.
--
--   Item 2 says that the components $C_i$ of the metric below a weight level coincide with the components of the MST edges below that level. Since a forest on $n$ vertices with $k$ components has $n-k$ edges, $T$ has exactly $|C_i|-1$ edges of weight at least $w_i$. This yields the layer identity for $M$.
--
--   **Formalization Note** Item 1 is the published `mst_path_bottleneck` applied to the weights $-w$. Graphs are `SimpleGraph.fromEdgeSet` of the relevant edge sets.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 3, proof of Claim 3.2 (p.10)

import Mathlib

namespace MetricTSPSublinear

open scoped Classical in
theorem mst_threshold_components {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ) (T : SimpleGraph (Fin (m + 1)))
    (hT : T.IsTree)
    (hmin : ∀ T' : SimpleGraph (Fin (m + 1)), T'.IsTree → ∑ e ∈ T.edgeFinset, w e ≤ ∑ e ∈ T'.edgeFinset, w e) :
    (∀ a b : Fin (m + 1), ∃ p : T.Walk a b, ∀ e ∈ p.edges, w e ≤ w s(a, b)) ∧
    ∀ (t : ℝ) (a b : Fin (m + 1)),
      (SimpleGraph.fromEdgeSet {e | w e < t}).Reachable a b →
      (SimpleGraph.fromEdgeSet {e | e ∈ T.edgeSet ∧ w e < t}).Reachable a b := by sorry

end MetricTSPSublinear
