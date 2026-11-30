-- Prove2me | Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
-- name    : BN.yVec_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:23:51.418573+00:00
-- url     : https://prove2.me/theorems/f9e59c33-b7f3-40b0-a51a-162497cb106e
-- title:
--   BN: y Vec one
-- statement:
--   The BN construction uses the y Vec one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L125-L126
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L125-L126

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}

theorem BN.yVec_one (ρ x : Fin p → ℝ) (j : Fin p) :
    yVec ρ x j 1 = Real.sqrt (ρ j) := by sorry
