-- Prove2me | Theorems.hex_e8.hex_f4.Thm_BN_mem_configRight_of_not_left
-- name    : BN.mem_configRight_of_not_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:21:18.299718+00:00
-- url     : https://prove2.me/theorems/e8f48e0e-c346-528e-a452-4031b3850313
-- title:
--   BN: mem config Right of not left
-- statement:
--   The BN construction uses the mem config Right of not left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L624-L627
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L624-L627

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

theorem BN.mem_configRight_of_not_left {z : n → Fin 2 → ℝ} {i0 i : n}
    (hi0 : i ≠ i0) (hl : i ∉ configLeft z) : i ∈ configRight z i0 := by sorry
