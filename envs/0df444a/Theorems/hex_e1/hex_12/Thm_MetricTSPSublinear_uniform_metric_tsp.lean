-- Prove2me | Theorems.hex_e1.hex_12.Thm_MetricTSPSublinear_uniform_metric_tsp
-- name    : MetricTSPSublinear.uniform_metric_tsp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:42:36.906788+00:00
-- url     : https://prove2.me/theorems/e1123fb3-3611-5d88-aed6-9c63e9a2b509
-- title:
--   Uniform metric: $\mathrm{TSP}=n=2K=M+1$
-- statement:
--   The optimal tour of the uniform metric. It completes the overview's second regime in Azarmehr–Behnezhad (Section 2.1: if $\mathrm{TSP}\approx M$ then $K\approx M/2$) and shows that the lower bound $2K\le\mathrm{TSP}$ of **Claim 3.3** ("$\max(M,2K)\le\mathrm{TSP}\le M+K$") is tight in this regime too.
--
--   **Setting.** For $n\ge2$, let $u$ be the uniform metric on $V=\{0,\dots,n-1\}$ ($u(i,j)=1$ for $i\ne j$). Let $\mathrm{TSP}$ be its optimal tour length, $K$ the Cut LP value and $M$ the MST weight.
--
--   **Claim.**
--   $$\mathrm{TSP}=n,\qquad \mathrm{TSP}=2K,\qquad \mathrm{TSP}=M+1 .$$
--
--   Together with $M=n-1$ and $K=n/2$ (platform theorem `MetricTSPSublinear.uniform_metric_tight`), the uniform metric has $\mathrm{TSP}=M+1\approx M$ and $K\approx M/2$. In contrast, the path metric has $\mathrm{TSP}=2M$ and $K=M$ (`MetricTSPSublinear.path_metric_tight`).
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claim 3.3 (Section 3, p.11); overview Section 2.1 (TSP ≈ M implies K ≈ M/2)

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem uniform_metric_tsp {n : ℕ} (hn : 2 ≤ n) :
    MetricTSP.tspOpt (fun i j : Fin n => if i = j then (0 : ℝ) else 1) = n ∧
    MetricTSP.tspOpt (fun i j : Fin n => if i = j then (0 : ℝ) else 1) =
      2 * cutLP (fun i j : Fin n => if i = j then (0 : ℝ) else 1) Finset.univ ∧
    MetricTSP.tspOpt (fun i j : Fin n => if i = j then (0 : ℝ) else 1) =
      DoublingMST.mstWeight (fun i j : Fin n => if i = j then (0 : ℝ) else 1) + 1 := by
  sorry

end MetricTSPSublinear
