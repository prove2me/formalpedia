-- Prove2me | Theorems.hex_fb.hex_53.Thm_Matrix_singularValues_of_card_le
-- name    : Matrix.singularValues_of_card_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:42:20.689377+00:00
-- url     : https://prove2.me/theorems/fb53083b-026a-5b7f-aa09-2f0134512122
-- title:
--   Matrix: singular Values of card le
-- statement:
--   The singular values after the domain dimension are zero.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L101-L105
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L101-L105

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.singularValues_of_card_le (A : Matrix m n 𝕜) {i : ℕ} (hi : Fintype.card n ≤ i) :
    A.singularValues i = 0 := by sorry
