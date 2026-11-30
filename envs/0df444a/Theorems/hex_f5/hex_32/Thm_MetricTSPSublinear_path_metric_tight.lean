-- Prove2me | Theorems.hex_f5.hex_32.Thm_MetricTSPSublinear_path_metric_tight
-- name    : MetricTSPSublinear.path_metric_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:31:01.358441+00:00
-- url     : https://prove2.me/theorems/f532afc5-8cc6-5a58-818c-f63d13372dd7
-- title:
--   Path metric: $M=K=n-1$, $\mathrm{TSP}=2(n-1)=M+K=2K$ (Claim 3.3 is tight)
-- statement:
--   The path metric is an extremal example for **Claim 3.3** of Azarmehr–Behnezhad ("It holds that $\max(M,2K)\le\mathrm{TSP}\le M+K$"). It is the overview's worked example (Figure 2.1: "$K=n-1=M$"), and it makes both the upper bound $M+K$ and the lower bound $2K$ of Claim 3.3 tight at once.
--
--   **Setting.** For $n\ge2$, let $p$ be the path metric on $V=\{0,\dots,n-1\}$, $p(i,j)=|i-j|$. Let $M$ be its MST weight, $K$ the optimal value of the Cut LP (P) on $V$, and $\mathrm{TSP}$ the optimal tour length.
--
--   **Claim.**
--   $$M=n-1,\qquad K=n-1,\qquad \mathrm{TSP}=2(n-1).$$
--
--   Consequently $\mathrm{TSP}=M+K=2K$, so neither inequality $\mathrm{TSP}\le M+K$ nor $2K\le\mathrm{TSP}$ of Claim 3.3 can be improved in general. Together with the uniform metric (where $K\approx M/2$), this exhibits both regimes of the overview: $\mathrm{TSP}\approx 2M$ with $K\approx M$, and $\mathrm{TSP}\approx M$ with $K\approx M/2$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claim 3.3 (Section 3, p.11) and the path example of Figure 2.1 (Section 2.1, pp.3-4)

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem path_metric_tight (n : ℕ) (hn : 2 ≤ n) :
    DoublingMST.mstWeight (fun i j : Fin n => |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) = (n : ℝ) - 1 ∧
    cutLP (fun i j : Fin n => |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) Finset.univ = (n : ℝ) - 1 ∧
    MetricTSP.tspOpt (fun i j : Fin n => |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) = 2 * ((n : ℝ) - 1) := by
  sorry

end MetricTSPSublinear
