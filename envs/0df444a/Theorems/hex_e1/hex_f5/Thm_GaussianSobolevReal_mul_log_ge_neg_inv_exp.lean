-- Prove2me | Theorems.hex_e1.hex_f5.Thm_GaussianSobolevReal_mul_log_ge_neg_inv_exp
-- name    : GaussianSobolevReal.mul_log_ge_neg_inv_exp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:53.86264+00:00
-- url     : https://prove2.me/theorems/e1f54826-c743-56b4-aaaa-107de55b6a68
-- title:
--   Gaussian Sobolev Real: mul log ge neg inv exp
-- statement:
--   The function phi(t) = t * log(t) is bounded below by -1/e for t ≥ 0.
--       This is proven using the fact that the minimum occurs at t = 1/e.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/OneDimGLSI.lean#L64-L100
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/OneDimGLSI.lean#L64-L100

import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_19.hex_e5.Def_SLT_GaussianLSI_OneDimGLSICompSmo
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_83.hex_f2.Def_SLT_ConvergenceL1Subseq
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_33.hex_bd.Def_SLT_GaussianLSI_OneDimGLSI
set_option autoImplicit false
open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal
open GaussianSobolevReal
open LogSobolev
noncomputable section
variable {μ : Measure ℝ}

theorem GaussianSobolevReal.mul_log_ge_neg_inv_exp (t : ℝ) (ht : 0 ≤ t) : -(1 / Real.exp 1) ≤ t * Real.log t := by sorry
