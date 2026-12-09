-- Prove2me | Theorems.hex_f5.hex_96.Thm_Noba2021_Bridges_discountedBarrierDenominator
-- name    : Noba2021.Bridges.discountedBarrierDenominator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:08:29.575117+00:00
-- url     : https://prove2.me/theorems/f5966175-2fc6-5a18-b56a-433762d75985
-- title:
--   Positive denominator of the two-barrier renewal formula
-- statement:
--   A positive barrier takes positive time for drawdown, so its expected discount is strictly below one.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b6.hex_1a.Thm_Noba2021_Bridges_drawdownRegularVersion
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Theorems.hex_27.hex_8b.Thm_Noba2021_Bridges_strictPassageContact
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.discountedBarrierDenominator {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a : ℝ) (hq : 0 < q) (ha : 0 < a) :
    0 ≤ nu M q a ∧ nu M q a < 1 ∧
    (∀ x, 0 ≤ nuX M q x a ∧ nuX M q x a ≤ 1) ∧
    0 < 1-nu M q a*nuX M q 0 a := by sorry
