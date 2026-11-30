-- Prove2me | Theorems.hex_f7.hex_57.Thm_Matrix_norm_leftSingularVector_of_singularValues_ne_zero
-- name    : Matrix.norm_leftSingularVector_of_singularValues_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:05:42.023124+00:00
-- url     : https://prove2.me/theorems/f757cc24-5b03-5bff-85aa-125cb057adb1
-- title:
--   Matrix: norm left Singular Vector of singular Values ne zero
-- statement:
--   Nonzero left singular vectors are unit vectors.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L260-L268
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L260-L268

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.norm_leftSingularVector_of_singularValues_ne_zero
    (A : Matrix m n 𝕜) {i : Fin (Fintype.card n)} (hi : A.singularValues i ≠ 0) :
    ‖A.leftSingularVector i‖ = 1 := by sorry
