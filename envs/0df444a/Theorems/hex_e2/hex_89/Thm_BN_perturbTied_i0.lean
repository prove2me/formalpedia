-- Prove2me | Theorems.hex_e2.hex_89.Thm_BN_perturbTied_i0
-- name    : BN.perturbTied_i0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:35:05.60023+00:00
-- url     : https://prove2.me/theorems/e289ae64-bea4-5b1c-87e5-8abe15144b63
-- title:
--   BN: perturb Tied i0
-- statement:
--   The BN construction uses the perturb Tied i0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L1001-L1003
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L1001-L1003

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
set_option maxHeartbeats 400000

theorem BN.perturbTied_i0 (z : n → Fin 2 → ℝ) (i0 : n) (v : Fin 2 → ℝ) (ε : ℝ) :
    perturbTied z i0 v ε i0 = z i0 := by sorry
