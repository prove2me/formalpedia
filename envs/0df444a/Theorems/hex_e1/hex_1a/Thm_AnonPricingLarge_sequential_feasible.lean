-- Prove2me | Theorems.hex_e1.hex_1a.Thm_AnonPricingLarge_sequential_feasible
-- name    : AnonPricingLarge.sequential_feasible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:55:45.841307+00:00
-- url     : https://prove2.me/theorems/e11ae5a3-318c-50a8-bd01-7322e850aeed
-- title:
--   Sequential posted pricing is feasible and incentive compatible
-- statement:
--   For every supply $k$ and any finite list of independent value distributions $F$, sequential posted-price revenue satisfies
--   $$\mathrm{SPP}_k(F)\le\mathrm{OPT}_k(F).$$
--   This comparison applies to arbitrary marginals and includes ties between prices.
-- source:
--   Y. Jin and Y. Li, Anonymous Pricing in Large Markets, https://arxiv.org/pdf/2601.16488v1, Section 2, pp. 4–5, the definitions of feasible incentive-compatible mechanisms, optimal revenue, and sequential posted pricing.

import Definitions.hex_7d.hex_47.Def_AnonPricingLarge_SPP
import Definitions.hex_d6.hex_ba.Def_AnonPricingLarge_OPT
open MeasureTheory AnonPricingLarge

theorem AnonPricingLarge.sequential_feasible {n : ℕ} (k : ℕ) (F : Fin n → ProbabilityMeasure ℝ) : SPP k F ≤ OPT k F := by sorry
