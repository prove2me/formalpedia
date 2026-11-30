-- Prove2me | Theorems.hex_f6.hex_a4.Thm_BN_isCompletelyPositive_extendByZeroT
-- name    : BN.isCompletelyPositive_extendByZeroT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:13:44.550177+00:00
-- url     : https://prove2.me/theorems/f6a457a8-8d52-5dc6-b93f-285fd8e722a0
-- title:
--   BN: is Completely Positive extend By Zero T
-- statement:
--   The BN construction uses the is Completely Positive extend By Zero T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2084-L2104
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2084-L2104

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

theorem BN.isCompletelyPositive_extendByZeroT {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : IsCompletelyPositive R) :
    IsCompletelyPositive (extendByZeroT (k := k) R) := by sorry
