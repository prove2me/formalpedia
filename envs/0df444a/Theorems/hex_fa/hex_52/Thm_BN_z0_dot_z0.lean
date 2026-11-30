-- Prove2me | Theorems.hex_fa.hex_52.Thm_BN_z0_dot_z0
-- name    : BN.z0_dot_z0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:33.899676+00:00
-- url     : https://prove2.me/theorems/fa522352-3e85-446a-afe8-2e61647a8848
-- title:
--   BN: z0 dot z0
-- statement:
--   The BN construction uses the z0 dot z0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L184-L185
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L184-L185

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

theorem BN.z0_dot_z0 : z0 ⬝ᵥ z0 = 1 := by sorry
