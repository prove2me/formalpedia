-- Prove2me | Theorems.hex_e5.hex_f1.Thm_GlobalTheory_T_exists_isDiamondMatrixGamma1Gamma0_of_coprime
-- name    : GlobalTheory.T.exists_isDiamondMatrixGamma1Gamma0_of_coprime
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:19:30.125399+00:00
-- url     : https://prove2.me/theorems/e5f11b4e-639b-4f87-9e6b-a161f260f41e
-- title:
--   T: exists is Diamond Matrix Gamma1 Gamma0 of coprime
-- statement:
--   The T construction uses the exists is Diamond Matrix Gamma1 Gamma0 of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsDiamondMatrixGamma1Gamma0OfCoprimeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsDiamondMatrixGamma1Gamma0OfCoprimeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsDiamondMatrixGamma1Gamma0OfCoprime
import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsDiamondMatrixGamma1Gamma0OfCoprimeStatement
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

theorem GlobalTheory.T.exists_isDiamondMatrixGamma1Gamma0_of_coprime : ∀ (N l d : ℕ), 0 < N → Nat.Coprime N l → Nat.Coprime d N → ∃ γ : SL(2, ℤ), IsDiam N l d γ := by sorry
