-- Prove2me | Theorems.hex_f1.hex_a3.Thm_Noba2021_Bridges_upperReflectedDiscountOrder
-- name    : Noba2021.Bridges.upperReflectedDiscountOrder
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:52:40.610949+00:00
-- url     : https://prove2.me/theorems/f1a34cef-56bc-5b8b-b72d-9d6f9ed3ef5a
-- title:
--   Reflected lower-exit discounts decrease in reserve and increase in the lower level
-- statement:
--   Compare upper-reflected trajectories pointwise and use the bounded discount and measurable passage readback.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a9.hex_6d.Thm_Noba2021_Bridges_measurableReflectedExitFunctional
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.upperReflectedDiscountOrder {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a : ℝ) (hq : 0 < q) :
    let R (l x : ℝ) := ∫ ω, disc q (firstBelow (upper M a x) l ω) ∂P
    (∀ l x, R l x ∈ Icc 0 1) ∧ (∀ l, Antitone (R l)) ∧ (∀ x, Monotone (fun l => R l x)) := by sorry
