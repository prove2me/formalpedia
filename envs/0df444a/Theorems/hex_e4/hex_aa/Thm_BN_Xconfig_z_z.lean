-- Prove2me | Theorems.hex_e4.hex_aa.Thm_BN_Xconfig_z_z
-- name    : BN.Xconfig_z_z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:50:42.685718+00:00
-- url     : https://prove2.me/theorems/e4aa93af-3387-490f-af91-fcdc5b139b44
-- title:
--   BN: Xconfig z z
-- statement:
--   The BN construction uses the Xconfig z z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L219-L222
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L219-L222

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

theorem BN.Xconfig_z_z (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (i h : Fin k) :
    Xconfig s t ρ x (idxZ i) (idxZ h) =
      Real.sqrt (s i) * Real.sqrt (s h) * (1 + t i * t h) := by sorry
