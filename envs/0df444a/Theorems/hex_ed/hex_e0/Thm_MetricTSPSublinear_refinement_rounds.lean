-- Prove2me | Theorems.hex_ed.hex_e0.Thm_MetricTSPSublinear_refinement_rounds
-- name    : MetricTSPSublinear.refinement_rounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:18:53.292415+00:00
-- url     : https://prove2.me/theorems/ede01eff-db4a-5939-8994-89b9a5b8c294
-- title:
--   Sec 2.2.1: terminal refinement stops within $1/\varepsilon$ iterations
-- statement:
--   The termination bound for terminal refinement in **Section 2.2.1 (The Computed Core)** of Azarmehr–Behnezhad: "The $r$-net $N$ is then added to $S$ if it holds that $K(S\cup N)\ge K(S)+\varepsilon M$ … It can be shown that $K(S)\le K$ for any vertex set $S\subseteq V$. Therefore, the process above stops within $1/\varepsilon$ iterations." Here $M\le\widehat M$ is the available estimate.
--
--   **Setting.**
--
--   1. $d$ is a metric on $V=\{0,\dots,n-1\}$ with minimum spanning tree weight $M$.
--   2. $\widehat M>0$ satisfies $M\le\widehat M$, and $\varepsilon>0$.
--   3. $S_0,S_1,\dots,S_J\subseteq V$ are the successive terminal sets, and each of the $J$ accepted refinement steps raises the Cut LP value by at least $\varepsilon\widehat M$:
--   $$K(S_{j+1})\ge K(S_j)+\varepsilon\widehat M\qquad(0\le j<J).$$
--
--   **Claim.**
--   $$J\le\frac1\varepsilon .$$
--
--   The proof combines $0\le K(S_0)$, the bound $K(S_J)\le K(V)=K\le M\le\widehat M$ (monotonicity `cutLP_mono` and Claim 3.2), and the counting of `lemma_5_2_iterations`.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.2.1 (The Computed Core), condition (3) and 'the process above stops within 1/eps iterations' (pp.5-6); Section 5 terminal refinement

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem refinement_rounds {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (ε Mhat : ℝ) (hε : 0 < ε) (hM : DoublingMST.mstWeight d ≤ Mhat) (hMpos : 0 < Mhat) (J : ℕ) (S : ℕ → Finset (Fin n))
    (hinc : ∀ j < J, cutLP d (S j) + ε * Mhat ≤ cutLP d (S (j + 1))) :
    (J : ℝ) ≤ 1 / ε := by sorry

end MetricTSPSublinear
