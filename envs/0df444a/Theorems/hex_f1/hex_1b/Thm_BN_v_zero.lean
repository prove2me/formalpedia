-- Prove2me | Theorems.hex_f1.hex_1b.Thm_BN_v_zero
-- name    : BN.v_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:06:18.788211+00:00
-- url     : https://prove2.me/theorems/f11b2d25-2164-579e-8f80-1778b8fdab91
-- title:
--   BN: v zero
-- statement:
--   The BN construction uses the v zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L63-L63
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L63-L63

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

theorem BN.v_zero (s : ℝ) : v s 0 = 1 := by sorry
