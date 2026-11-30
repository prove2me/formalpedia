-- Prove2me | Theorems.hex_9e.hex_64.Thm_Erdos390_WholePaper_sum_roughSaiasNaturalThetaWeightVariation_mul_fourth_le_hyperbola_compact
-- name    : Erdos390.WholePaper.sum_roughSaiasNaturalThetaWeightVariation_mul_fourth_le_hyperbola_compact
-- status  : Proved
-- author  : @doctosil
-- created : 2026-09-17T17:50:55.438815+00:00
-- url     : https://prove2.me/theorems/9e640955-f5ce-4713-8472-552bc0b24fce
-- title:
--   Fourth-power weighted variation of the natural theta weight
-- statement:
--   Let $C\ge0$ and $2\le a\le b\le X$ be natural numbers with $\log X/\log a\le5$. Let $\Theta_X(m)$ be the natural Saias main term at $(\lfloor X/m\rfloor,m)$ divided by $\log m$. Then
--   $$\sum_{m=a}^{b-1}|\Theta_X(m+1)-\Theta_X(m)|\frac{Cm}{\log^4m}\le16\left(\frac{CX(2+\log b)}{\log^5a}+\frac{CX(1+\log b)}{\log^6a}\right)+\frac{CX}{\log^5a}\left(1+\frac2{\log a}\right).$$
--
--   This controls the lower-face Abel weight using the same logarithmic precision as the selector estimate.
-- source:
--   https://github.com/ShouqiaoW/erdos/blob/61325b10bbdc29f4fb5e0618b414b9f2189333ad/390/lean/Erdos390/WholePaper/RoughSaiasSharpCorrectionTarget.lean#L1449-L1573

import Definitions.hex_9b.hex_42.Def_erdos390_remaining_analytic_propositions_008

theorem Erdos390.WholePaper.sum_roughSaiasNaturalThetaWeightVariation_mul_fourth_le_hyperbola_compact : Erdos390.RemainingAnalyticGoal008_035 := by sorry
