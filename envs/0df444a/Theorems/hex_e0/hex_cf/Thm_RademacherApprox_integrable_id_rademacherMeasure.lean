-- Prove2me | Theorems.hex_e0.hex_cf.Thm_RademacherApprox_integrable_id_rademacherMeasure
-- name    : RademacherApprox.integrable_id_rademacherMeasure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:58:55.883129+00:00
-- url     : https://prove2.me/theorems/e0cf6b63-ed8c-5581-809e-2fbcb14f89e5
-- title:
--   Rademacher Approx: integrable id rademacher Measure
-- statement:
--   Integrability of identity on the Rademacher measure.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L62-L70
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L62-L70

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

theorem RademacherApprox.integrable_id_rademacherMeasure : Integrable id rademacherMeasure := by sorry
