-- Prove2me | Theorems.hex_fd.hex_ab.Thm_LeastSquares_IsStarShaped_smul_mem
-- name    : LeastSquares.IsStarShaped.smul_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:33:52.851269+00:00
-- url     : https://prove2.me/theorems/fdab1fd3-2825-5d21-9c12-764b1b074829
-- title:
--   Is Star Shaped: smul mem
-- statement:
--   For star-shaped H, h ∈ H and α ∈ [0,1] implies α • h ∈ H
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L39-L42
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/Localization.lean#L39-L42

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.IsStarShaped.smul_mem {H : Set (X → ℝ)} (hH : IsStarShaped H)
    {h : X → ℝ} (hh : h ∈ H) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    α • h ∈ H := by sorry
