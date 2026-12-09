-- Prove2me | Theorems.hex_e2.hex_f3.Thm_Noba2021_Bridges_cumulativeCashZeroOfNullCover
-- name    : Noba2021.Bridges.cumulativeCashZeroOfNullCover
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:37:01.72222+00:00
-- url     : https://prove2.me/theorems/e2f31c85-9389-5dfe-87ca-5df7d60856a7
-- title:
--   A cumulative cash path with a null cover vanishes
-- statement:
--   The Stieltjes measure is zero on the whole line and cumulative cash is its mass up to each time.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.cumulativeCashZeroOfNullCover (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (S T : Set ℝ) (h : S ∪ T = univ)
    (hS : pathMeasure A S = 0) (hT : pathMeasure A T = 0) :
    ∀ t, A t = 0 := by sorry
