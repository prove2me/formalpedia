-- Prove2me | Theorems.hex_f7.hex_52.Thm_MetricTSPSublinear_tsp_ge_mst_ratio
-- name    : MetricTSPSublinear.tsp_ge_mst_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:14:19.135303+00:00
-- url     : https://prove2.me/theorems/f752cf89-db3b-57fe-a053-6562aa1538d3
-- title:
--   $nM\le(n-1)\,\mathrm{TSP}$
-- statement:
--   A sharp form of the lower bound $M\le\mathrm{TSP}$ of **Claim 3.3** of Azarmehr–Behnezhad: on $n$ points, the MST weight is at most a $(1-1/n)$ fraction of the optimal tour,
--   $$n\,M\le(n-1)\,\mathrm{TSP}.$$
--   The bound is tight for $n=2$, where $M=d(0,1)$ and $\mathrm{TSP}=2d(0,1)$, and for the uniform metric, where $M=n-1$ and $\mathrm{TSP}=n$.
--
--   **Setting.** Let $d$ be a metric on $V=\{0,\dots,n-1\}$ with $n\ge1$. Let $M$ be its minimum spanning tree weight and $\mathrm{TSP}$ its optimal tour cost.
--
--   **Claim.**
--   $$n\cdot M\;\le\;(n-1)\cdot\mathrm{TSP}.$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claim 3.3 (Section 3, p.11; lower bound M <= TSP)

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem tsp_ge_mst_ratio {n : ℕ} (hn : 1 ≤ n) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) :
    (n : ℝ) * DoublingMST.mstWeight d ≤ ((n : ℝ) - 1) * MetricTSP.tspOpt d := by
  sorry

end MetricTSPSublinear
