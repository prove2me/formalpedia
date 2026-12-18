-- Prove2me | Theorems.hex_eb.hex_fa.Thm_ExplainInfoDesign_theorem_4_1_lower
-- name    : ExplainInfoDesign.theorem_4_1_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:32:37.306832+00:00
-- url     : https://prove2.me/theorems/ebfaff31-ee60-5c37-9d90-81e571166613
-- title:
--   $\mathrm{OPT}_{\mathcal I}(K)\le (m+1)\,\mathrm{OPT}^{\mathrm{convex}}_{\mathcal I}(K)$
-- statement:
--   Let $m\ge1$, $K\ge1$, let $F$ be a continuous prior on $[0,1]^m$ (absolutely continuous with full support) and $u:[0,1]^m\to[0,1]$ upper semicontinuous. Then
--   $$\mathrm{OPT}_{\mathcal I}(K)\le (m+1)\,\mathrm{OPT}^{\mathrm{convex}}_{\mathcal I}(K),$$
--   i.e. $\mathrm{PoE}^{\mathrm{convex}}(\mathcal I,K)\ge 1/(m+1)$.
--
--   This is the lower-bound half of Theorem 4.1; it is stated for every $K\ge1$ so that it can also be used in Theorem 4.2.
-- source:
--   Chen, Lin, Tang, Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, https://arxiv.org/abs/2508.14196v4, Theorem 4.1, lower-bound part (Section 4.1.1, pp. 15-19)

import Mathlib
import Definitions.hex_6a.hex_9a.Def_ExplainInfoDesign_ConvexPartitional
open MeasureTheory Set

namespace ExplainInfoDesign

theorem theorem_4_1_lower (m : ℕ) (hm : 1 ≤ m) (K : ℕ) (hK : 1 ≤ K) (F : Measure (Fin m → ℝ))
    (u : (Fin m → ℝ) → ℝ) (hF : IsContinuousPrior (cube m) F) (hu : IsUtility (cube m) u) :
    OPT F u K ≤ ((m : ℝ) + 1) * OPTconvex (cube m) F u K := by sorry

end ExplainInfoDesign
