-- Prove2me | Theorems.hex_ea.hex_45.Thm_BN_e0_dot_v
-- name    : BN.e0_dot_v
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:10:48.723134+00:00
-- url     : https://prove2.me/theorems/ea45070d-eff5-53dc-97f3-9bf8696ee474
-- title:
--   BN: e0 dot v
-- statement:
--   The BN construction uses the e0 dot v property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L225-L226
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L225-L226

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
set_option autoImplicit true
open Matrix
open scoped Matrix
open BN
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]
set_option linter.unusedSectionVars false
noncomputable section
open Finset
variable {k p : ℕ}

theorem BN.e0_dot_v (ti : ℝ) : e (0 : Fin 3) ⬝ᵥ v ti = 1 := by sorry
