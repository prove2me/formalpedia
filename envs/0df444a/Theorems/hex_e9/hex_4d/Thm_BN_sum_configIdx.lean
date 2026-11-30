-- Prove2me | Theorems.hex_e9.hex_4d.Thm_BN_sum_configIdx
-- name    : BN.sum_configIdx
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:10:38.851133+00:00
-- url     : https://prove2.me/theorems/e94d097a-9207-55eb-b83b-cd62180bbc23
-- title:
--   BN: sum config Idx
-- statement:
--   The BN construction uses the sum config Idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L95-L102
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L95-L102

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

theorem BN.sum_configIdx (f : ConfigIdx k p → ℝ) :
    ∑ α, f α =
      f idxZ0 + ∑ i : Fin k, f (idxZ i) + ∑ j : Fin p, f (idxY j) := by sorry
