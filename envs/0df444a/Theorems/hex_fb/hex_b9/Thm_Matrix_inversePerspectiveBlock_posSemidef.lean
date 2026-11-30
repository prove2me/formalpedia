-- Prove2me | Theorems.hex_fb.hex_b9.Thm_Matrix_inversePerspectiveBlock_posSemidef
-- name    : Matrix.inversePerspectiveBlock_posSemidef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:22:16.952222+00:00
-- url     : https://prove2.me/theorems/fbb99a23-6c6b-5668-8690-9cd63395ed8d
-- title:
--   Matrix: inverse Perspective Block pos Semidef
-- statement:
--   The Schur-complement block matrix witnessing the inverse perspective is PSD.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L423-L428
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L423-L428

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
variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]

theorem Matrix.inversePerspectiveBlock_posSemidef
    (B : Matrix m k ℝ) {D : Matrix k k ℝ} (hD : D.PosDef) :
    (fromBlocks (B * D⁻¹ * Bᴴ) B Bᴴ D).PosSemidef := by sorry
