-- Prove2me | Theorems.hex_ef.hex_67.Thm_GaussianLSI_continuous_fderiv_of_continuous_deriv
-- name    : GaussianLSI.continuous_fderiv_of_continuous_deriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:21:53.340006+00:00
-- url     : https://prove2.me/theorems/ef6740ca-8ec2-5568-959d-cd2f6417905c
-- title:
--   Gaussian LSI: continuous fderiv of continuous deriv
-- statement:
--   The Gaussian LSI construction uses the continuous fderiv of continuous deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TensorizedGLSI.lean#L96-L114
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TensorizedGLSI.lean#L96-L114

import Definitions.hex_33.hex_bd.Def_SLT_GaussianLSI_OneDimGLSI
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped BigOperators ENNReal
open GaussianLSI

theorem GaussianLSI.continuous_fderiv_of_continuous_deriv (f : ℝ → ℝ)
    (h_deriv : Continuous (fun x => deriv f x)) :
    Continuous (fun x => fderiv ℝ f x) := by sorry
