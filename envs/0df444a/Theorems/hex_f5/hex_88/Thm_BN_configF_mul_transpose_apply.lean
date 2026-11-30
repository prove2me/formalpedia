-- Prove2me | Theorems.hex_f5.hex_88.Thm_BN_configF_mul_transpose_apply
-- name    : BN.configF_mul_transpose_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:00:46.037657+00:00
-- url     : https://prove2.me/theorems/f588c475-8ed4-457c-a157-0202cce67277
-- title:
--   BN: config F mul transpose apply
-- statement:
--   The BN construction uses the config F mul transpose apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L197-L201
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L197-L201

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

theorem BN.configF_mul_transpose_apply (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (α β : ConfigIdx k p) :
    (configF s t ρ x * (configF s t ρ x)ᵀ) α β =
      configF s t ρ x α ⬝ᵥ configF s t ρ x β := by sorry
