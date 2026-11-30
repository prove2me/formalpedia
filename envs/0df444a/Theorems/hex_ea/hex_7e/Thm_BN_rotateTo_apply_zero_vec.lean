-- Prove2me | Theorems.hex_ea.hex_7e.Thm_BN_rotateTo_apply_zero_vec
-- name    : BN.rotateTo_apply_zero_vec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:49:53.539299+00:00
-- url     : https://prove2.me/theorems/ea7e40a6-cc34-5869-91f7-e33e55124a80
-- title:
--   BN: rotate To apply zero vec
-- statement:
--   The BN construction uses the rotate To apply zero vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L110-L112
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L110-L112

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

theorem BN.rotateTo_apply_zero_vec (u : Fin 2 → ℝ) : rotateTo u 0 = 0 := by sorry
