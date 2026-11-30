-- Prove2me | Theorems.hex_f1.hex_b5.Thm_P2M_BN_config__nonneg_2ee7ca7d86da
-- name    : P2M_BN_config__nonneg_2ee7ca7d86da
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:46:49.838429+00:00
-- url     : https://prove2.me/theorems/f1b5e508-0c0f-44b7-89b1-d31be17930a3
-- title:
--   P2 M BN config  nonneg 2ee7ca7d86da: P2 M BN config  nonneg 2ee7ca7d86da
-- statement:
--   The P2 M BN config  nonneg 2ee7ca7d86da construction uses the P2 M BN config  nonneg 2ee7ca7d86da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L252-L253
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L252-L253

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

theorem P2M_BN_config__nonneg_2ee7ca7d86da {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) : 0 ≤ configσ s := by sorry

alias «BN».«configσ_nonneg» := P2M_BN_config__nonneg_2ee7ca7d86da
