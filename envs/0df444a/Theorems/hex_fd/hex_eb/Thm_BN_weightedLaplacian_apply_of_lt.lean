-- Prove2me | Theorems.hex_fd.hex_eb.Thm_BN_weightedLaplacian_apply_of_lt
-- name    : BN.weightedLaplacian_apply_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:34:52.438003+00:00
-- url     : https://prove2.me/theorems/fdeb717f-e00a-5d02-a501-c8630e081c46
-- title:
--   BN: weighted Laplacian apply of lt
-- statement:
--   The BN construction uses the weighted Laplacian apply of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2527-L2543
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2527-L2543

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
variable {n : Type*} [Fintype n] [DecidableEq n]
variable [LinearOrder n]

theorem BN.weightedLaplacian_apply_of_lt (ℓ : n → n → ℝ) {i j : n} (hij : i < j) :
    weightedLaplacian ℓ i j = -ℓ i j := by sorry
