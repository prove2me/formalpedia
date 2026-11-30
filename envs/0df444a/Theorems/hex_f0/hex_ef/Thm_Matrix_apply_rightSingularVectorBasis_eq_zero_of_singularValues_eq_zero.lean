-- Prove2me | Theorems.hex_f0.hex_ef.Thm_Matrix_apply_rightSingularVectorBasis_eq_zero_of_singularValues_eq_zero
-- name    : Matrix.apply_rightSingularVectorBasis_eq_zero_of_singularValues_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:05:32.774487+00:00
-- url     : https://prove2.me/theorems/f0ef5150-d30a-5ec6-a098-07b8a6fc299f
-- title:
--   Matrix: apply right Singular Vector Basis eq zero of singular Values eq zero
-- statement:
--   Right singular vectors with zero singular value lie in the kernel of `A`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L208-L221
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L208-L221

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.apply_rightSingularVectorBasis_eq_zero_of_singularValues_eq_zero
    (A : Matrix m n 𝕜) {i : Fin (Fintype.card n)} (hi : A.singularValues i = 0) :
    A.toEuclideanLin (A.rightSingularVectorBasis i) = 0 := by sorry
