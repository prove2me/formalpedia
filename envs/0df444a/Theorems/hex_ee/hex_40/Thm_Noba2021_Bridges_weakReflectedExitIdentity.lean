-- Prove2me | Theorems.hex_ee.hex_40.Thm_Noba2021_Bridges_weakReflectedExitIdentity
-- name    : Noba2021.Bridges.weakReflectedExitIdentity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:02:59.673814+00:00
-- url     : https://prove2.me/theorems/ee4030ce-7d69-576c-8c99-cb7f19df88aa
-- title:
--   Strict and limiting weak reflected discounts decompose at the upper contact
-- statement:
--   Approach the lower boundary through positive levels and use the simultaneous exit sandwich at continuity points.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a4.hex_38.Thm_Noba2021_Bridges_positiveShrinkingThresholdSequence
import Theorems.hex_f1.hex_a3.Thm_Noba2021_Bridges_upperReflectedDiscountOrder
import Theorems.hex_24.hex_99.Thm_Noba2021_Bridges_upperReflectedLowerLevelShift
import Theorems.hex_e2.hex_c0.Thm_Noba2021_Bridges_upperReflectedExitTransform
import Theorems.hex_81.hex_c7.Thm_Noba2021_Bridges_liftedLowerBoundaryExitSandwich
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.weakReflectedExitIdentity {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a : ℝ) (hq : 0 < q) (ha : 0 < a) :
    ∃ S W : ℝ → ℝ, Antitone S ∧ Antitone W ∧
      (∀ x, S x ∈ Icc 0 1 ∧ W x ∈ Icc 0 1) ∧ S a = nu M q a ∧
      (∀ c, (∀ b ∈ Ioo 0 a, c ≤ nu M q b) → c ≤ W a) ∧
      (∀ x ∈ Ioo 0 a, ContinuousWithinAt (phiUp M q a) (Icc 0 a) x →
        ContinuousWithinAt (phiDown M q a) (Icc 0 a) x →
        S x = phiDown M q a x + phiUp M q a x * S a ∧
        W x = phiDown M q a x + phiUp M q a x * W a) := by sorry
