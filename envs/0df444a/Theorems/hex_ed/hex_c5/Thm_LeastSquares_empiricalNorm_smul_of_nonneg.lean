-- Prove2me | Theorems.hex_ed.hex_c5.Thm_LeastSquares_empiricalNorm_smul_of_nonneg
-- name    : LeastSquares.empiricalNorm_smul_of_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:33:48.16183+00:00
-- url     : https://prove2.me/theorems/edc53dc4-cc7e-5928-9e06-5758a65a1489
-- title:
--   Least Squares: empirical Norm smul of nonneg
-- statement:
--   For α ≥ 0, ‖α • h‖_n = α * ‖h‖_n
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L74-L86
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L74-L86

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.empiricalNorm_smul_of_nonneg {f : Fin n → ℝ} {α : ℝ} (hα : 0 ≤ α) :
    empiricalNorm n (α • f) = α * empiricalNorm n f := by sorry
