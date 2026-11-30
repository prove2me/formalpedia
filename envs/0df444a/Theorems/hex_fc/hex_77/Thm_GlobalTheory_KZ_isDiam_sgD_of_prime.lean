-- Prove2me | Theorems.hex_fc.hex_77.Thm_GlobalTheory_KZ_isDiam_sgD_of_prime
-- name    : GlobalTheory.KZ.isDiam_sgD_of_prime
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:34.944908+00:00
-- url     : https://prove2.me/theorems/fc777cb2-d16f-424b-aeea-fac9312ef587
-- title:
--   KZ: is Diam sg D of prime
-- statement:
--   The KZ construction uses the is Diam sg D of prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDiamondMatrixChosenDiamondMatrixGamma1Gamma0.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDiamondMatrixChosenDiamondMatrixGamma1Gamma0.lean#L40-L43

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_31.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiamondMatrixChosenDiamondMatrixGamma1Gamma0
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
open GlobalTheory GlobalTheory.KZ

theorem GlobalTheory.KZ.isDiam_sgD_of_prime : ∀ (N l d : ℕ), l.Prime → 0 < N → Nat.Coprime N l → Nat.Coprime d N →
    IsDiam N l d (sgD N l d) := by sorry
