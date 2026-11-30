-- Prove2me | Theorems.hex_fe.hex_12.Thm_MetricTSPSublinear_tsp_metric_compare
-- name    : MetricTSPSublinear.tsp_metric_compare
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:31:26.048762+00:00
-- url     : https://prove2.me/theorems/fe121cdc-dde5-5dfc-ab17-10d69a0ca96e
-- title:
--   TSP under metric distortion: $\mathrm{TSP}_d\le\mathrm{TSP}_{d'}\le c\,\mathrm{TSP}_d$
-- statement:
--   This is the tour counterpart of the Cut LP comparison lemma `cutLP_metric_compare`. It is the robustness property the paper's algorithms rely on when they run on rounded or approximate distances instead of the true metric (Azarmehr–Behnezhad, Section 9, where distances are rounded and a multiplicative distortion translates into the same distortion of the estimated quantities).
--
--   **Setting.** Let $d,d'$ be nonnegative cost functions on $V=\{0,\dots,n-1\}$ and $c\ge0$ with
--   $$d(u,v)\;\le\;d'(u,v)\;\le\;c\,d(u,v)\qquad\text{for all }u,v .$$
--   Write $\mathrm{TSP}_d$ for the minimum over cyclic orderings $\pi$ of $\sum_i d(\pi(i),\pi(i+1))$, indices taken modulo $n$.
--
--   **Claim.**
--   $$\mathrm{TSP}_d\;\le\;\mathrm{TSP}_{d'}\;\le\;c\,\mathrm{TSP}_d .$$
--
--   Together with `cutLP_metric_compare`, the quantities $M$, $K$ and $\mathrm{TSP}$ of Claims 3.2–3.3 all change by at most a factor $c$ under a $c$-distortion of the metric.
--
--   **Formalization Note.** No triangle inequality is needed. Nonnegativity of $d$ (and hence of $d'$) is only used so that the infimum defining $\mathrm{TSP}$ is bounded below.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9 (rounded distances) and Claims 3.2-3.3

import Definitions.hex_fa.hex_29.Def_MetricTSP_model

namespace MetricTSPSublinear

theorem tsp_metric_compare {n : ℕ} (d d' : Fin n → Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hd0 : ∀ u v, 0 ≤ d u v) (hle : ∀ u v, d u v ≤ d' u v) (hle' : ∀ u v, d' u v ≤ c * d u v) :
    MetricTSP.tspOpt d ≤ MetricTSP.tspOpt d' ∧ MetricTSP.tspOpt d' ≤ c * MetricTSP.tspOpt d := by
  sorry

end MetricTSPSublinear
