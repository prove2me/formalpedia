-- Prove2me | Theorems.hex_f6.hex_c1.Thm_BN_isCompletelyPositive_M_gram_iff_nonzero
-- name    : BN.isCompletelyPositive_M_gram_iff_nonzero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:12:35.196609+00:00
-- url     : https://prove2.me/theorems/f6c177fc-9cce-5bf3-9f9a-d09d12418818
-- title:
--   BN: is Completely Positive M gram iff nonzero
-- statement:
--   **HP07** for planar Grams: drop the zero vectors.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L525-L538
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L525-L538

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.isCompletelyPositive_M_gram_iff_nonzero (z : n → Fin 2 → ℝ) :
    IsCompletelyPositive (M (gram z)) ↔
      IsCompletelyPositive (M (gram fun i : {i // z i ≠ 0} => z i)) := by sorry
