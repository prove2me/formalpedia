-- Prove2me | Theorems.hex_e7.hex_78.Thm_BN_zVec_dot_yVec
-- name    : BN.zVec_dot_yVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:46:21.470927+00:00
-- url     : https://prove2.me/theorems/e7783e50-25b3-5186-8ca4-5248403e35ac
-- title:
--   BN: z Vec dot y Vec
-- statement:
--   The BN construction uses the z Vec dot y Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L201-L205
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L201-L205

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

theorem BN.zVec_dot_yVec (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (i : Fin k) (j : Fin p) :
    zVec s t i ⬝ᵥ yVec ρ x j =
      Real.sqrt (s i) * Real.sqrt (ρ j) * (t i - x j) := by sorry
