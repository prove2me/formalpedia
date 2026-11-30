-- Prove2me | Theorems.hex_f7.hex_79.Thm_EfronSteinApp_measurable_coord
-- name    : EfronSteinApp.measurable_coord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:13:49.19037+00:00
-- url     : https://prove2.me/theorems/f779126a-8734-59e5-824b-23a06132f1c3
-- title:
--   Efron Stein App: measurable coord
-- statement:
--   Coordinate projection is measurable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L362-L363
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L362-L363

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

theorem EfronSteinApp.measurable_coord (i : Fin n) : Measurable (fun x : RademacherSpace n => x i) := by sorry
