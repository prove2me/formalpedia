-- Prove2me | Theorems.hex_f6.hex_36.Thm_Matrix_trace_mul_cfc_log_self_eq_sum_eigenvalues_log
-- name    : Matrix.trace_mul_cfc_log_self_eq_sum_eigenvalues_log
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:23:49.71753+00:00
-- url     : https://prove2.me/theorems/f636a51a-f500-55d0-9b9b-2cdfb4ce79b9
-- title:
--   Matrix: trace mul cfc log self eq sum eigenvalues log
-- statement:
--   The self-entropy trace term `tr(A log A)` as a sum over Hermitian eigenvalues.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1486-L1510
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1486-L1510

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

theorem Matrix.trace_mul_cfc_log_self_eq_sum_eigenvalues_log
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    trace (A * CFC.log A) =
      ∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i) := by sorry
