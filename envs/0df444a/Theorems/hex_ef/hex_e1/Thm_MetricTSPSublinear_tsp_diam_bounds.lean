-- Prove2me | Theorems.hex_ef.hex_e1.Thm_MetricTSPSublinear_tsp_diam_bounds
-- name    : MetricTSPSublinear.tsp_diam_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:17:19.248741+00:00
-- url     : https://prove2.me/theorems/efe15ecf-d612-5ba7-b49f-61be1c3cdec3
-- title:
--   $2d(u,v)\le\mathrm{TSP}\le nD$
-- statement:
--   The optimal tour is sandwiched between twice any distance and $n$ times the diameter. These are the crude scale bounds that fix the range of $\mathrm{TSP}$ when Azarmehr–Behnezhad discretize distances and guess scales (Sections 3 and 8). They complement the Cut LP bounds `cutLP_pair_diam` and `cutLP_le_card_diam`.
--
--   **Setting.** Let $d$ be a metric on $V=\{0,\dots,n-1\}$ and let $\mathrm{TSP}$ be its optimal tour cost.
--
--   **Claim.**
--
--   1. For all $u,v\in V$,
--   $$2\,d(u,v)\le\mathrm{TSP}.$$
--   2. If $d(u,v)\le D$ for all $u,v$, then
--   $$\mathrm{TSP}\le n\,D.$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 3 (Claim 3.3, TSP >= 2K) and scale ranges for discretization (Section 8)

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric

namespace MetricTSPSublinear

theorem tsp_diam_bounds {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) :
    (∀ u v : Fin n, 2 * d u v ≤ MetricTSP.tspOpt d) ∧
    ∀ D : ℝ, (∀ u v : Fin n, d u v ≤ D) → MetricTSP.tspOpt d ≤ (n : ℝ) * D := by
  sorry

end MetricTSPSublinear
