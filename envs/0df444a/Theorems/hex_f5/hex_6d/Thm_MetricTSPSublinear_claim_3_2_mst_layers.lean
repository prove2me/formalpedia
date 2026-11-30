-- Prove2me | Theorems.hex_f5.hex_6d.Thm_MetricTSPSublinear_claim_3_2_mst_layers
-- name    : MetricTSPSublinear.claim_3_2_mst_layers
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:31:44.751879+00:00
-- url     : https://prove2.me/theorems/f56dd4fb-04b8-4b86-81fb-a834335c434b
-- title:
--   Claim 3.2: $M=\sum_i(w_i-w_{i-1})(|C_i|-1)$
-- statement:
--   The MST layer identity in the proof of **Claim 3.2** of Azarmehr–Behnezhad: "let $w_1<w_2<\dots<w_N$ denote the distinct weights in the metric, let $w_0=0$, and let $C_i$ denote the connected components w.r.t. edges of weight at most $w_{i-1}$. Then, it holds that $M=\sum_i(w_i-w_{i-1})(|C_i|-1)$."
--
--   **Setting.**
--
--   1. The vertex set is $\{0,\dots,m\}$, and $w$ is a real weight on unordered pairs (the metric).
--   2. $T$ is a minimum spanning tree of the complete graph, of weight $M=\sum_{e\in T}w(e)$.
--   3. The thresholds $0=t_0<t_1<\dots<t_N$ are strictly increasing, and every pair has weight $w(e)=t_{k(e)}$ for some $k(e)\le N$. In the paper the $t_i$ are the distinct weights $w_i$.
--   4. $C_i$ is the set of connected components of the graph of pairs of weight $<t_i$, equivalently of weight at most $t_{i-1}$.
--
--   **Claim.**
--   $$M=\sum_{i=1}^N(t_i-t_{i-1})\,(|C_i|-1).$$
--
--   Combined with step $(*)$ (`claim_3_2_component_cuts`) and the layer decomposition of the LP objective (`claim_3_2_layer_cake`), this gives the lower bound $K\ge M/2$ of Claim 3.2.
--
--   **Formalization Note** Layers are indexed $i=0,\dots,N-1$ in Lean, standing for the paper's $i+1$. $|C_i|$ is `Nat.card` of the connected components of `fromEdgeSet {e | w e < t (i+1)}`.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 3, proof of Claim 3.2 (p.10)

import Mathlib

namespace MetricTSPSublinear

open scoped Classical in
theorem claim_3_2_mst_layers {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ) (T : SimpleGraph (Fin (m + 1)))
    (hT : T.IsTree)
    (hmin : ∀ T' : SimpleGraph (Fin (m + 1)), T'.IsTree → ∑ e ∈ T.edgeFinset, w e ≤ ∑ e ∈ T'.edgeFinset, w e)
    (N : ℕ) (t : ℕ → ℝ) (ht0 : t 0 = 0) (hmono : StrictMono t) (k : Sym2 (Fin (m + 1)) → ℕ)
    (hk : ∀ e, k e ≤ N) (hwk : ∀ e, w e = t (k e)) :
    ∑ e ∈ T.edgeFinset, w e = ∑ i ∈ Finset.range N, (t (i + 1) - t i) *
      ((Nat.card (SimpleGraph.fromEdgeSet {e : Sym2 (Fin (m + 1)) | w e < t (i + 1)}).ConnectedComponent : ℝ) - 1) := by sorry

end MetricTSPSublinear
