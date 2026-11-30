-- Prove2me | Theorems.hex_eb.hex_b1.Thm_Matrix_singularQuotient_rightSingularVectorBasis
-- name    : Matrix.singularQuotient_rightSingularVectorBasis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:46:54.421316+00:00
-- url     : https://prove2.me/theorems/ebb12f00-ffe0-5c7b-b466-8960a48bf18e
-- title:
--   Matrix: singular Quotient right Singular Vector Basis
-- statement:
--   Right singular vectors attain the corresponding singular value in the singular quotient.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1499-L1505
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/CourantFischer.lean#L1499-L1505

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.singularQuotient_rightSingularVectorBasis
    (A : Matrix m n 𝕜) (i : Fin (Fintype.card n)) :
    LinearMap.singularQuotient A.toEuclideanLin (A.rightSingularVectorBasis i) =
      A.singularValues i := by sorry
