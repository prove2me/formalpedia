-- Prove2me | Theorems.hex_fc.hex_9f.Thm_GlobalTheory_CompanionTheory_TensorComplete_smodEq_span_iff
-- name    : GlobalTheory.CompanionTheory.TensorComplete.smodEq_span_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:17:08.763114+00:00
-- url     : https://prove2.me/theorems/fc9fada6-c130-41ac-a315-c3d316562212
-- title:
--   Tensor Complete: smod Eq span iff
-- statement:
--   The Tensor Complete construction uses the smod Eq span iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsAdicCompleteOfPowSmulEqZero.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsAdicCompleteOfPowSmulEqZero.lean#L13-L17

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
variable {A : Type} [CommRing A] (π : A)

theorem GlobalTheory.CompanionTheory.TensorComplete.smodEq_span_iff {M : Type} [AddCommGroup M] [Module A M] (n : ℕ) (x y : M) :
    x ≡ y [SMOD (Ideal.span {π} ^ n • ⊤ : Submodule A M)] ↔ ∃ z : M, π ^ n • z = x - y := by sorry
