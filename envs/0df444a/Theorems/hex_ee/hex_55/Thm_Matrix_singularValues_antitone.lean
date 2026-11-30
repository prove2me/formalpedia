-- Prove2me | Theorems.hex_ee.hex_55.Thm_Matrix_singularValues_antitone
-- name    : Matrix.singularValues_antitone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:42:13.414316+00:00
-- url     : https://prove2.me/theorems/ee557a81-50ef-5539-8cb0-886ffb1f99d5
-- title:
--   Matrix: singular Values antitone
-- statement:
--   Singular values are arranged in weakly decreasing order.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L91-L92
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/Basic.lean#L91-L92

import Mathlib.Analysis.InnerProductSpace.SingularValues
import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
set_option autoImplicit false
open Module
noncomputable section
open Matrix
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

theorem Matrix.singularValues_antitone (A : Matrix m n 𝕜) : Antitone A.singularValues := by sorry
