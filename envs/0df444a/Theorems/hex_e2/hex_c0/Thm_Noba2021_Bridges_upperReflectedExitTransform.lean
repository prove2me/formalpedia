-- Prove2me | Theorems.hex_e2.hex_c0.Thm_Noba2021_Bridges_upperReflectedExitTransform
-- name    : Noba2021.Bridges.upperReflectedExitTransform
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:53:25.862541+00:00
-- url     : https://prove2.me/theorems/e2c0530f-a0f6-5294-b4f5-65dd9771c3af
-- title:
--   Exact reflected lower-exit transform decomposes at the first unreflected exit
-- statement:
--   Restart at a record on the upper event; the lower event has unchanged passage.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_0e.hex_5a.Thm_Noba2021_Bridges_upperReflectedExitAtFirstContact
import Theorems.hex_a9.hex_6d.Thm_Noba2021_Bridges_measurableReflectedExitFunctional
import Theorems.hex_d4.hex_fa.Thm_Noba2021_Bridges_stoppedCompetingExitDiscountFactor
import Theorems.hex_30.hex_85.Thm_Noba2021_Bridges_adaptedStrictPassageStopping
import Theorems.hex_23.hex_13.Thm_Noba2021_Bridges_exitPayoffIntegrable
import Theorems.hex_0e.hex_65.Thm_Noba2021_Bridges_discountAtSumOfTimes
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_e9.hex_81.Thm_Noba2021_Bridges_stoppedObservableFutureJoint
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.upperReflectedExitTransform {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a x : ℝ) (hq : 0 < q) (ha : 0 < a) (hx : x ∈ Icc 0 a) :
    (∫ ω, disc q (firstBelow (upper M a x) 0 ω) ∂P) =
      phiDown M q a x + phiUp M q a x * nu M q a := by sorry
