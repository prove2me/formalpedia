-- Prove2me | Theorems.hex_e4.hex_6a.Thm_BN_extendByZeroT_sum
-- name    : BN.extendByZeroT_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:21:11.238478+00:00
-- url     : https://prove2.me/theorems/e46a1614-c011-5acc-95c8-bb49c5e5f7b2
-- title:
--   BN: extend By Zero T sum
-- statement:
--   The BN construction uses the extend By Zero T sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2218-L2235
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2218-L2235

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

theorem BN.extendByZeroT_sum {ι : Type*} [Fintype ι] (f : ι → Matrix (Fin p) (Fin p) ℝ) :
    extendByZeroT (k := k) (∑ i, f i) = ∑ i, extendByZeroT (k := k) (f i) := by sorry
