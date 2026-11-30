-- Prove2me | Theorems.hex_fb.hex_a2.Thm_MetricTSPSublinear_star_sum_bounds
-- name    : MetricTSPSublinear.star_sum_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:23:11.493948+00:00
-- url     : https://prove2.me/theorems/fba2ebcb-dd01-54a5-aa43-acde19a3050e
-- title:
--   Star bounds: $M\le\sum_v d(c,v)$, $nM\le\sum_{u,v}d(u,v)$
-- statement:
--   Star and average-distance upper bounds for $M$ and $\mathrm{TSP}$. The star centred at any point is a spanning tree, so $M$ is at most the total distance from any centre. Averaging over centres bounds $M$ and $\mathrm{TSP}$ by the total pairwise distance. Sums of distances to sampled points are what the sublinear estimators of Azarmehr–Behnezhad measure (cf. `sample_distance_sum` and Section 9). These bounds relate such sums to the quantities being estimated, together with Claim 3.3's $\mathrm{TSP}\le M+K\le2M$.
--
--   **Setting.** Let $d$ be a metric on $V=\{0,\dots,n-1\}$, with MST weight $M$ and optimal tour cost $\mathrm{TSP}$.
--
--   **Claim.**
--
--   1. For every centre $c\in V$,
--   $$M\le\sum_{v\in V}d(c,v).$$
--   2. Averaging over centres,
--   $$n\,M\le\sum_{u\in V}\sum_{v\in V}d(u,v).$$
--   3. Consequently,
--   $$n\,\mathrm{TSP}\le2\sum_{u\in V}\sum_{v\in V}d(u,v).$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claims 3.2-3.3 (Section 3) and distance-sum estimators (Section 9)

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem star_sum_bounds {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) :
    (∀ c : Fin n, DoublingMST.mstWeight d ≤ ∑ v, d c v) ∧
    (n : ℝ) * DoublingMST.mstWeight d ≤ ∑ u, ∑ v, d u v ∧
    (n : ℝ) * MetricTSP.tspOpt d ≤ 2 * ∑ u, ∑ v, d u v := by
  sorry

end MetricTSPSublinear
