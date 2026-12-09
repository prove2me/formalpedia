-- Prove2me | Theorems.hex_f0.hex_b0.Thm_Noba2021_Bridges_barrierRightSlopeFromRegularLowerOrigin
-- name    : Noba2021.Bridges.barrierRightSlopeFromRegularLowerOrigin
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T21:13:06.545434+00:00
-- url     : https://prove2.me/theorems/f0b0d432-918a-565b-9f7a-cc7dfb91542b
-- title:
--   The barrier value has right slope beta at a downward-regular lower endpoint
-- statement:
--   Integrate the upper and lower exit transforms from zero, where they tend respectively to zero and one.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.barrierRightSlopeFromRegularLowerOrigin {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Base M) (q a β : ℝ) (hq : 0<q) (ha : 0<a)
    (hDown : ∀ᵐ ω ∂P, firstBelow M.X 0 ω=0) :
    Tendsto (fun x : ℝ => (v M q β a x-v M q β a 0)/x) (𝓝[>] 0) (𝓝 β) := by sorry
