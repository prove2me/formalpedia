-- Prove2me | Theorems.hex_fd.hex_2b.Thm_BN_configInvFE_some
-- name    : BN.configInvFE_some
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:18:21.877949+00:00
-- url     : https://prove2.me/theorems/fd2b4e5e-f099-58c5-a0c0-acad20e63032
-- title:
--   BN: config Inv FE some
-- statement:
--   The BN construction uses the config Inv FE some property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1206-L1237
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1206-L1237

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

theorem BN.configInvFE_some (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j)
    (hγ : 0 < configγ s t ρ x) (i : Fin k) :
    configInvFE s t ρ x (some i) =
      (configD t ρ x i)⁻¹ •
        (v (t i) + (configγ s t ρ x)⁻¹ • Vvec t (configQ s t ρ x)) := by sorry
