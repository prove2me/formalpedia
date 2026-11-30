-- Prove2me | Theorems.hex_ff.hex_d3.Thm_EfronSteinApp_aestronglyMeasurable_rademacherSumProd
-- name    : EfronSteinApp.aestronglyMeasurable_rademacherSumProd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:00:46.487077+00:00
-- url     : https://prove2.me/theorems/ffd31602-cc32-5513-8cc2-1f8ffdebd3c7
-- title:
--   Efron Stein App: aestrongly Measurable rademacher Sum Prod
-- statement:
--   The Rademacher sum is AEStronglyMeasurable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L399-L401
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L399-L401

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open EfronSteinApp
open RademacherApprox
variable (n : ℕ)

theorem EfronSteinApp.aestronglyMeasurable_rademacherSumProd :
    AEStronglyMeasurable (rademacherSumProd n) (rademacherProductMeasure n) := by sorry
