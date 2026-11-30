-- Prove2me | Theorems.hex_df.hex_dc.Thm_MetricTSPSublinear_two_points_values
-- name    : MetricTSPSublinear.two_points_values
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:58:43.262424+00:00
-- url     : https://prove2.me/theorems/dfdc75e7-9d26-5127-9970-4e5645b29bdf
-- title:
--   Two points: $M=K=d(0,1)$, $\mathrm{TSP}=2d(0,1)$
-- statement:
--   The base case $n=2$ of the three quantities in Claims 3.2–3.3 of Azarmehr–Behnezhad. With two points $K=M$ and $\mathrm{TSP}=2K=M+K$, so the inequalities $K\le M$, $2K\le\mathrm{TSP}$ and $\mathrm{TSP}\le M+K$ are all equalities; only $\tfrac12M\le K$ is strict (for $d(0,1)>0$).
--
--   **Setting.** Let $d$ be a metric on two points $\{0,1\}$. Let $M$ be the MST weight, $K$ the Cut LP value and $\mathrm{TSP}$ the optimal tour length.
--
--   **Claim.**
--   $$M=d(0,1),\qquad K=d(0,1),\qquad \mathrm{TSP}=2\,d(0,1).$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claims 3.2-3.3 (Section 3, p.11)

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem two_points_values (d : Fin 2 → Fin 2 → ℝ) (hd : DoublingMST.IsMetric d) :
    DoublingMST.mstWeight d = d 0 1 ∧ cutLP d Finset.univ = d 0 1 ∧
      MetricTSP.tspOpt d = 2 * d 0 1 := by
  sorry

end MetricTSPSublinear
