-- Prove2me | Theorems.hex_f7.hex_8d.Thm_MetricTSPSublinear_nn_lower_bounds
-- name    : MetricTSPSublinear.nn_lower_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:36:49.475835+00:00
-- url     : https://prove2.me/theorems/f78d0dba-c1a5-5680-afea-f50c77130d69
-- title:
--   Nearest-neighbour lower bounds for $\mathrm{TSP}$ and $M$
-- statement:
--   Nearest-neighbour lower bounds for $\mathrm{TSP}$ and $M$. If every point $u$ is at distance at least $\delta(u)$ from all other points, then
--   $$\sum_u\delta(u)\le\mathrm{TSP}\qquad\text{and}\qquad\sum_u\delta(u)\le2M.$$
--   Lower bounds of this nearest-neighbour type are the basis of the "isolated point" charging in Azarmehr–Behnezhad: a point far from all others forces a proportional contribution to every tour (cf. Claim 3.3 and Sections 5 and 8). This is the $\mathrm{TSP}$/$M$ counterpart of `cutLP_nearest_neighbor_lb`.
--
--   **Setting.** Let $d$ be a metric on $V=\{0,\dots,n-1\}$ with $n\ge2$, with MST weight $M$ and optimal tour cost $\mathrm{TSP}$. Let $\delta:V\to\mathbb R$ satisfy $\delta(u)\le d(u,v)$ for all $u\ne v$.
--
--   **Claim.**
--
--   1. $$\sum_{u\in V}\delta(u)\le\mathrm{TSP}.$$
--   2. $$\sum_{u\in V}\delta(u)\le2M.$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claims 3.2-3.3 (Section 3) and isolated-point charging (Sections 5, 8)

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem nn_lower_bounds {n : ℕ} (hn : 2 ≤ n) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (δ : Fin n → ℝ) (hδ : ∀ u v, u ≠ v → δ u ≤ d u v) :
    ∑ v, δ v ≤ MetricTSP.tspOpt d ∧ ∑ v, δ v ≤ 2 * DoublingMST.mstWeight d := by
  sorry

end MetricTSPSublinear
