-- Prove2me | Theorems.hex_ff.hex_f0.Thm_RademacherApprox_IndepRademacherSeq_integrable
-- name    : RademacherApprox.IndepRademacherSeq.integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:57:20.695927+00:00
-- url     : https://prove2.me/theorems/fff0d5f6-8f9c-5709-9fc9-306436ae1fcd
-- title:
--   Indep Rademacher Seq: integrable
-- statement:
--   Rademacher random variables are bounded (taking values in {-1, 1}), hence integrable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L169-L175
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L169-L175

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
variable {Ω : Type*} [MeasurableSpace Ω]
variable (Ω : Type*) [MeasurableSpace Ω]
variable {Ω}
variable {P : ProbabilityMeasure Ω}

theorem RademacherApprox.IndepRademacherSeq.integrable (seq : IndepRademacherSeq Ω P) (i : ℕ) :
    Integrable (seq.ε i) (↑P) := by sorry
