-- Prove2me | Theorems.hex_e6.hex_f0.Thm_GlobalTheory_CompanionTheory_TensorComplete_pow_natCast_smul_tensor_eq_zero
-- name    : GlobalTheory.CompanionTheory.TensorComplete.pow_natCast_smul_tensor_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:16:56.982802+00:00
-- url     : https://prove2.me/theorems/e6f0cf4b-6012-5fc6-81ef-d7ed5a996975
-- title:
--   Tensor Complete: pow nat Cast smul tensor eq zero
-- statement:
--   The Tensor Complete construction uses the pow nat Cast smul tensor eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsAdicCompleteOfPowSmulEqZero.lean#L161-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsAdicCompleteOfPowSmulEqZero.lean#L161-L171

import Mathlib
import Definitions.hex_00.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdicCompleteOfPowSmulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensorComplete
variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [IsLocalRing R]

theorem GlobalTheory.CompanionTheory.TensorComplete.pow_natCast_smul_tensor_eq_zero {O T : Type} [CommRing O] [Algebra R O] [AddCommGroup T]
    [Module R T] (p E : ℕ) (h : ∀ x : T, (p : R) ^ E • x = 0) (t : O ⊗[R] T) :
    (p : O) ^ E • t = 0 := by sorry
