-- Prove2me | Theorems.hex_fd.hex_e1.Thm_Matrix_self_adjoint_apply_leftSingularVector
-- name    : Matrix.self_adjoint_apply_leftSingularVector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:43:19.49895+00:00
-- url     : https://prove2.me/theorems/fde1e1b6-f122-5694-a60a-d8d508ae4c28
-- title:
--   Matrix: self adjoint apply left Singular Vector
-- statement:
--   The left singular vectors satisfy `A A† u_i = s_i² u_i`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L570-L586
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L570-L586

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.self_adjoint_apply_leftSingularVector
    (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    (A.toEuclideanLin ∘ₗ LinearMap.adjoint A.toEuclideanLin) (A.leftSingularVector i) =
      ((A.singularValues i ^ 2 : ℝ) : 𝕜) • A.leftSingularVector i := by sorry
