-- Prove2me | Theorems.hex_eb.hex_16.Thm_LeastSquares_euclidean_norm_eq_sqrt_n_mul_empiricalNorm
-- name    : LeastSquares.euclidean_norm_eq_sqrt_n_mul_empiricalNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:58:32.592922+00:00
-- url     : https://prove2.me/theorems/eb169da2-c116-508a-811f-78ada55f0a36
-- title:
--   Least Squares: euclidean norm eq sqrt n mul empirical Norm
-- statement:
--   The Euclidean norm of g(x₁,...,xₙ) equals √n · ‖g‖_n.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/MasterErrorBound.lean#L68-L79
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/MasterErrorBound.lean#L68-L79

import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}

theorem LeastSquares.euclidean_norm_eq_sqrt_n_mul_empiricalNorm (hn : 0 < n) (g : X → ℝ) (x : Fin n → X) :
    Real.sqrt (∑ i, (g (x i))^2) = Real.sqrt n * empiricalNorm n (fun i => g (x i)) := by sorry
