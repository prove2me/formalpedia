-- Prove2me | Theorems.hex_f4.hex_b5.Thm_Noba2021_Bridges_finiteHorizonCashBounds
-- name    : Noba2021.Bridges.finiteHorizonCashBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:20:35.07218+00:00
-- url     : https://prove2.me/theorems/f4b5afe6-a016-57b4-a05e-fa17e18de29f
-- title:
--   Finite-horizon discounted cash bounds
-- statement:
--   Compare the exponential weight on the closed interval with its endpoint and initial values.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_2e.hex_26.Thm_Noba2021_Bridges_cashHorizonNegativeNull
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.finiteHorizonCashBounds (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t) (q : ℝ) (hq : 0 ≤ q) (T : ℝ≥0) :
    let V := ∫⁻ t in Icc (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-q*t)) ∂(pathMeasure A)
    ENNReal.ofReal (Real.exp (-q*(T:ℝ))) * ENNReal.ofReal (A T) ≤ V ∧ V ≤ ENNReal.ofReal (A T) := by sorry
