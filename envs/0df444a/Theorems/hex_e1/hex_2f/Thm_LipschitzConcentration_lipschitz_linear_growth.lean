-- Prove2me | Theorems.hex_e1.hex_2f.Thm_LipschitzConcentration_lipschitz_linear_growth
-- name    : LipschitzConcentration.lipschitz_linear_growth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:22:14.545572+00:00
-- url     : https://prove2.me/theorems/e12f0f51-800e-5de4-a606-2237a88f289c
-- title:
--   Lipschitz Concentration: lipschitz linear growth
-- statement:
--   Lipschitz functions have linear growth
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LipschitzProperty.lean#L25-L37
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LipschitzProperty.lean#L25-L37

import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function
open LipschitzConcentration
variable {n : ℕ}

theorem LipschitzConcentration.lipschitz_linear_growth (f : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : LipschitzWith (Real.toNNReal L) f) (w : Fin n → ℝ) :
    |f w| ≤ |f 0| + L * ‖w‖ := by sorry
