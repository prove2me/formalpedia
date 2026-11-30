-- Prove2me | Theorems.hex_e9.hex_29.Thm_Matrix_leftRightDenominatorMatrix_affine
-- name    : Matrix.leftRightDenominatorMatrix_affine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:23:22.437048+00:00
-- url     : https://prove2.me/theorems/e929bd26-f0dc-52a5-9840-1689db8d7c29
-- title:
--   Matrix: left Right Denominator Matrix affine
-- statement:
--   The Matrix construction uses the left Right Denominator Matrix affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L877-L884
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L877-L884

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
set_option autoImplicit false
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator Topology
open MeasureTheory
open NormedSpace
open Module
open Filter
noncomputable section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [Fintype n]

theorem Matrix.leftRightDenominatorMatrix_affine
    (A₁ A₂ B₁ B₂ : Matrix n n ℝ) (t a b : ℝ) :
    leftRightDenominatorMatrix (a • A₁ + b • A₂) (a • B₁ + b • B₂) t =
      a • leftRightDenominatorMatrix A₁ B₁ t +
        b • leftRightDenominatorMatrix A₂ B₂ t := by sorry
