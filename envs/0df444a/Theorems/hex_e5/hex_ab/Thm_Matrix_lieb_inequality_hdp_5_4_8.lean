-- Prove2me | Theorems.hex_e5.hex_ab.Thm_Matrix_lieb_inequality_hdp_5_4_8
-- name    : Matrix.lieb_inequality_hdp_5_4_8
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:26:19.394184+00:00
-- url     : https://prove2.me/theorems/e5ab397a-7c49-54cf-8d70-e9137d084b89
-- title:
--   Matrix: lieb inequality hdp 5 4 8
-- statement:
--   HDP Theorem 5.4.8, Lieb inequality.
--
--   For a fixed real symmetric matrix `H`, the function
--   `X ↦ tr exp(H + log X)` is concave on the positive-definite real symmetric matrices.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1994-L1997
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1994-L1997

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

theorem Matrix.lieb_inequality_hdp_5_4_8
    (H : Matrix n n ℝ) (hH : H.IsHermitian) :
    ConcaveOn ℝ (positiveDefiniteSymmetricMatrices n) (liebTraceFunction H) := by sorry
