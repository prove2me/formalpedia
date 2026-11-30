-- Prove2me | Theorems.hex_fc.hex_28.Thm_BN_elimSchurR_eq_woodbury
-- name    : BN.elimSchurR_eq_woodbury
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:09:36.577876+00:00
-- url     : https://prove2.me/theorems/fc28a08e-c9e3-5a13-8c86-9d91d2a26a69
-- title:
--   BN: elim Schur R eq woodbury
-- statement:
--   **SC09.**
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1849-L1915
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L1849-L1915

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

theorem BN.elimSchurR_eq_woodbury (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j) (hγ : 0 < configγ s t ρ x) :
    elimSchurR s t ρ x =
      configLred s t ρ x hs hρ hγ +
        configU s t ρ x hs hρ hγ *
          ((1 : Matrix (Fin 3) (Fin 3) ℝ) +
              (configFE s t ρ x)ᵀ * (configLEE s t ρ x)⁻¹ * configFE s t ρ x)⁻¹ *
          (configU s t ρ x hs hρ hγ)ᵀ := by sorry
