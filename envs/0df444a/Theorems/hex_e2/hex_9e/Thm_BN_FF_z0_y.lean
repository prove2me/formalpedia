-- Prove2me | Theorems.hex_e2.hex_9e.Thm_BN_FF_z0_y
-- name    : BN.FF_z0_y
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:37:41.867224+00:00
-- url     : https://prove2.me/theorems/e29e5db7-5816-5af6-8533-f67900f2d2d8
-- title:
--   BN: FF z0 y
-- statement:
--   The BN construction uses the FF z0 y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L516-L519
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L516-L519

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
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)

theorem BN.FF_z0_y (j : Fin p) :
    (configF s t ρ x * (configF s t ρ x)ᵀ) idxZ0 (idxY j) = ρ j * x j ^ 2 := by sorry
