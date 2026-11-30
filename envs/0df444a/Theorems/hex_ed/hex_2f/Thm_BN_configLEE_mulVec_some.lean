-- Prove2me | Theorems.hex_ed.hex_2f.Thm_BN_configLEE_mulVec_some
-- name    : BN.configLEE_mulVec_some
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:15:18.646286+00:00
-- url     : https://prove2.me/theorems/ed2f4bbe-3027-5c7e-a9c9-c970146a99c4
-- title:
--   BN: config LEE mul Vec some
-- statement:
--   The BN construction uses the config LEE mul Vec some property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L739-L751
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L739-L751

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

theorem BN.configLEE_mulVec_some (v : Option (Fin k) → ℝ) (i : Fin k) :
    (configLEE s t ρ x *ᵥ v) (some i) =
      -s i * v none + s i * configD t ρ x i * v (some i) := by sorry
