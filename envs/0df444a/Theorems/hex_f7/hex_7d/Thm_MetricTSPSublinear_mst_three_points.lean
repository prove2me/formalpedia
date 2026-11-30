-- Prove2me | Theorems.hex_f7.hex_7d.Thm_MetricTSPSublinear_mst_three_points
-- name    : MetricTSPSublinear.mst_three_points
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:02:54.747104+00:00
-- url     : https://prove2.me/theorems/f77d13f3-c505-5906-a29d-ce63e59f3a45
-- title:
--   Three points: $M$ = perimeter $-$ longest side
-- statement:
--   The minimum spanning tree on three points is the perimeter minus the longest side. Together with `cutLP_triangle` ($K=\tfrac12\cdot$perimeter) and `tsp_three_points` ($\mathrm{TSP}=$ perimeter), this settles the base case $n=3$ of Claims 3.2–3.3 of Azarmehr–Behnezhad. In this case the inequality $K\le M$ of Claim 3.2 says exactly that the longest side is at most half the perimeter, which is the triangle inequality.
--
--   **Setting.** Let $d$ be a metric on three points $\{0,1,2\}$ with minimum spanning tree weight $M$.
--
--   **Claim.**
--   $$M=d(0,1)+d(1,2)+d(2,0)-\max\bigl(d(0,1),d(1,2),d(2,0)\bigr).$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claims 3.2-3.3 (Section 3, p.11)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem mst_three_points (d : Fin 3 → Fin 3 → ℝ) (hd : DoublingMST.IsMetric d) :
    DoublingMST.mstWeight d = d 0 1 + d 1 2 + d 2 0 - max (d 0 1) (max (d 1 2) (d 2 0)) := by
  sorry

end MetricTSPSublinear
