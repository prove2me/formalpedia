-- Prove2me | Theorems.hex_e9.hex_05.Thm_Matrix_hasEigenvalue_conjTranspose_mul_self_sq_singularValues
-- name    : Matrix.hasEigenvalue_conjTranspose_mul_self_sq_singularValues
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:42:30.999596+00:00
-- url     : https://prove2.me/theorems/e90556f0-dbc6-5200-93fb-bddde3c53f74
-- title:
--   Matrix: has Eigenvalue conj Transpose mul self sq singular Values
-- statement:
--   The square of each singular value is an eigenvalue of the literal matrix `Aᴴ * A`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L135-L139
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L135-L139

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.hasEigenvalue_conjTranspose_mul_self_sq_singularValues [DecidableEq m]
    (A : Matrix m n 𝕜) {i : ℕ} (hi : i < Fintype.card n) :
    Module.End.HasEigenvalue (Aᴴ * A).toEuclideanLin (A.singularValues i ^ 2) := by sorry
