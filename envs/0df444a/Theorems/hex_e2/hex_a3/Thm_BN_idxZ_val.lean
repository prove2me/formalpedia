-- Prove2me | Theorems.hex_e2.hex_a3.Thm_BN_idxZ_val
-- name    : BN.idxZ_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:46:17.007049+00:00
-- url     : https://prove2.me/theorems/e2a39d71-b495-4ce9-84a0-c240b41f88c0
-- title:
--   BN: idx Z val
-- statement:
--   The BN construction uses the idx Z val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L58-L59
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L58-L59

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

theorem BN.idxZ_val (i : Fin k) : (idxZ (p := p) i).val = i.val + 1 := by sorry
