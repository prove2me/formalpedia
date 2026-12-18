-- Prove2me | Theorems.hex_ee.hex_2b.Thm_ExplainInfoDesign_theorem_3_2_lower
-- name    : ExplainInfoDesign.theorem_3_2_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:32:25.956418+00:00
-- url     : https://prove2.me/theorems/ee2b34ec-7785-5259-963d-fb35f9e76fae
-- title:
--   Uniform prior: $\mathrm{OPT}^{\mathrm{part}}(K')\ge\frac23\mathrm{OPT}(K)$ for $K'\ge 3K/2$
-- statement:
--   Let $F=\mathrm{Uniform}[0,1]$, $u:[0,1]\to[0,1]$ upper semicontinuous, $K\ge2$ and $K'$ with $3K\le2K'$. Then
--   $$\mathrm{OPT}^{\mathrm{part}}_{\mathcal I}(K')\ge\frac23\,\mathrm{OPT}_{\mathcal I}(K).$$
-- source:
--   Chen, Lin, Tang, Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, https://arxiv.org/abs/2508.14196v4, Theorem 3.2, first part (pp. 12-13)

import Mathlib
import Definitions.hex_22.hex_66.Def_ExplainInfoDesign_IntervalPartitional
open MeasureTheory Set

namespace ExplainInfoDesign

theorem theorem_3_2_lower (u : ℝ → ℝ) (hu : IsUtility stateInterval u) (K K' : ℕ) (hK : 2 ≤ K)
    (hK' : 3 * K ≤ 2 * K') : (2 / 3 : ℝ) * OPT unifUnit u K ≤ OPTpart unifUnit u K' := by sorry

end ExplainInfoDesign
