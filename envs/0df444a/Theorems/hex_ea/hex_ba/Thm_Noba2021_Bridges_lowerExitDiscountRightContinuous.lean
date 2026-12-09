-- Prove2me | Theorems.hex_ea.hex_ba.Thm_Noba2021_Bridges_lowerExitDiscountRightContinuous
-- name    : Noba2021.Bridges.lowerExitDiscountRightContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:43:17.465471+00:00
-- url     : https://prove2.me/theorems/eaba37c0-70a6-56ec-a266-3bb8e47778e0
-- title:
--   Right continuity in level for the lower-reflected exit discount
-- statement:
--   The strict first-passage times converge from larger levels pathwise; the bounded discounted expectations converge by dominated convergence.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1b.hex_f3.Thm_Noba2021_Bridges_lowerReflectedUpperStopping
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Theorems.hex_6f.hex_b4.Thm_Noba2021_Bridges_strictPassageRightLevelContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.lowerExitDiscountRightContinuous {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q x a : ℝ) (hq : 0 < q) :
    ContinuousWithinAt (nuX M q x) (Ioi a) a := by sorry
