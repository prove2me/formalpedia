-- Prove2me | Theorems.hex_f2.hex_ba.Thm_EfronSteinApp_coord_values_ae
-- name    : EfronSteinApp.coord_values_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:01:09.128629+00:00
-- url     : https://prove2.me/theorems/f2ba3f4f-4606-4c2e-a8cd-e346d087d0d9
-- title:
--   Efron Stein App: coord values ae
-- statement:
--   All coordinates are ±1 almost surely on the product space.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L404-L406
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L404-L406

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

theorem EfronSteinApp.coord_values_ae (i : Fin n) :
    ∀ᵐ x ∂(rademacherProductMeasure n), x i = 1 ∨ x i = -1 := by sorry
