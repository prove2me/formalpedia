-- Prove2me | Theorems.hex_e6.hex_7a.Thm_BN_v_one
-- name    : BN.v_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:06:18.450347+00:00
-- url     : https://prove2.me/theorems/e67a9b65-77e5-5796-be13-7ac7683eede4
-- title:
--   BN: v one
-- statement:
--   The BN construction uses the v one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L64-L64
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L64-L64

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

theorem BN.v_one (s : ℝ) : v s 1 = -Real.sqrt 2 * s := by sorry
