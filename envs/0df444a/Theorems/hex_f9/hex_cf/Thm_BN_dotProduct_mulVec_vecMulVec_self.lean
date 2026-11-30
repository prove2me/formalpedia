-- Prove2me | Theorems.hex_f9.hex_cf.Thm_BN_dotProduct_mulVec_vecMulVec_self
-- name    : BN.dotProduct_mulVec_vecMulVec_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:53.035391+00:00
-- url     : https://prove2.me/theorems/f9cf2e23-cea8-5b29-bda1-e5ad50f26540
-- title:
--   BN: dot Product mul Vec vec Mul Vec self
-- statement:
--   The quadratic form of an outer product is a square: `x ⬝ (v vᵀ) x = (v ⬝ x)²`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L52-L54
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L52-L54

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section

theorem BN.dotProduct_mulVec_vecMulVec_self (w x : Fin 3 → ℝ) :
    x ⬝ᵥ vecMulVec w w *ᵥ x = (w ⬝ᵥ x) ^ 2 := by sorry
