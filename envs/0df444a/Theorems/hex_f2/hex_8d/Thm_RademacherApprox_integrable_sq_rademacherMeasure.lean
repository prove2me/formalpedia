-- Prove2me | Theorems.hex_f2.hex_8d.Thm_RademacherApprox_integrable_sq_rademacherMeasure
-- name    : RademacherApprox.integrable_sq_rademacherMeasure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:12:56.077134+00:00
-- url     : https://prove2.me/theorems/f28d7478-f374-56a0-bea7-e6e8448b0d61
-- title:
--   Rademacher Approx: integrable sq rademacher Measure
-- statement:
--   Integrability of square on the Rademacher measure.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L73-L81
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L73-L81

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Notation
import Mathlib.Probability.Moments.Variance
import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open RademacherApprox

theorem RademacherApprox.integrable_sq_rademacherMeasure : Integrable (fun x => x^2) rademacherMeasure := by sorry
