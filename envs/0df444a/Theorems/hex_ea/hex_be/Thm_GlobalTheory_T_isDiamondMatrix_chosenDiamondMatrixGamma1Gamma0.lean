-- Prove2me | Theorems.hex_ea.hex_be.Thm_GlobalTheory_T_isDiamondMatrix_chosenDiamondMatrixGamma1Gamma0
-- name    : GlobalTheory.T.isDiamondMatrix_chosenDiamondMatrixGamma1Gamma0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:27:55.781341+00:00
-- url     : https://prove2.me/theorems/eabe79a8-7f90-4ba1-b194-d2c9d1b90b96
-- title:
--   T: is Diamond Matrix chosen Diamond Matrix Gamma1 Gamma0
-- statement:
--   The T construction uses the is Diamond Matrix chosen Diamond Matrix Gamma1 Gamma0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDiamondMatrixChosenDiamondMatrixGamma1Gamma0Statement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDiamondMatrixChosenDiamondMatrixGamma1Gamma0Statement.lean#L8-L9

import Mathlib
import Definitions.hex_31.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiamondMatrixChosenDiamondMatrixGamma1Gamma0
import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_b9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiamondMatrixChosenDiamondMatrixGamma1Gamma0Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isDiamondMatrix_chosenDiamondMatrixGamma1Gamma0 : ∀ (N l d : ℕ), l.Prime → 0 < N → Nat.Coprime N l → Nat.Coprime d N → IsDiam N l d (sgD N l d) := by sorry
