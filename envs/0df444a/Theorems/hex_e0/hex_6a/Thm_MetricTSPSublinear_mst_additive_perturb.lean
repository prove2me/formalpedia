-- Prove2me | Theorems.hex_e0.hex_6a.Thm_MetricTSPSublinear_mst_additive_perturb
-- name    : MetricTSPSublinear.mst_additive_perturb
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:24:05.161137+00:00
-- url     : https://prove2.me/theorems/e06a5647-7baf-54d5-afe3-3b625d42752c
-- title:
--   Additive MST stability: $|M_d-M_{d'}|\le(n-1)\varepsilon$
-- statement:
--   Additive stability of the minimum spanning tree weight. If all distances are perturbed by at most $\varepsilon$, as when distances are rounded in the implementation of the estimators of Azarmehr–Behnezhad (Section 9), then $M$ moves by at most $(n-1)\varepsilon$, because a spanning tree has exactly $n-1$ edges. This complements `tsp_additive_perturb` ($|\Delta\mathrm{TSP}|\le n\varepsilon$) and the multiplicative `mst_metric_compare`.
--
--   **Setting.** Let $n\ge1$ and let $d,d'$ be nonnegative cost functions on $V=\{0,\dots,n-1\}$ with
--   $$|d(u,v)-d'(u,v)|\le\varepsilon\qquad\text{for all }u,v .$$
--   Let $M_d$ denote the minimum spanning tree weight of the complete graph on $V$, where the edge $\{u,v\}$ weighs $\min(d(u,v),d(v,u))$.
--
--   **Claim.**
--   $$|M_d-M_{d'}|\;\le\;(n-1)\,\varepsilon .$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9 (approximate/rounded distances); Claim 3.2

import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem mst_additive_perturb {n : ℕ} (hn : 1 ≤ n) (d d' : Fin n → Fin n → ℝ) (hd0 : ∀ u v, 0 ≤ d u v)
    (hd0' : ∀ u v, 0 ≤ d' u v) (ε : ℝ) (hε : ∀ u v, |d u v - d' u v| ≤ ε) :
    |DoublingMST.mstWeight d - DoublingMST.mstWeight d'| ≤ ((n : ℝ) - 1) * ε := by
  sorry

end MetricTSPSublinear
