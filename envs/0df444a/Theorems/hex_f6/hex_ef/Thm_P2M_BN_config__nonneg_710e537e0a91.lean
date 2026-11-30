-- Prove2me | Theorems.hex_f6.hex_ef.Thm_P2M_BN_config__nonneg_710e537e0a91
-- name    : P2M_BN_config__nonneg_710e537e0a91
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:24:37.588201+00:00
-- url     : https://prove2.me/theorems/f6ef7a1d-4730-4df0-9f05-cf4760af852f
-- title:
--   P2 M BN config  nonneg 710e537e0a91: P2 M BN config  nonneg 710e537e0a91
-- statement:
--   The P2 M BN config  nonneg 710e537e0a91 construction uses the P2 M BN config  nonneg 710e537e0a91 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L166-L172
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L166-L172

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

theorem P2M_BN_config__nonneg_710e537e0a91 (s t : Fin k → ℝ) {ρ : Fin p → ℝ} (hρ : ∀ j, 0 < ρ j)
    (x : Fin p → ℝ) (hs : ∀ i, 0 < s i) :
    0 ≤ configγ s t ρ x := by sorry

alias «BN».«configγ_nonneg» := P2M_BN_config__nonneg_710e537e0a91
