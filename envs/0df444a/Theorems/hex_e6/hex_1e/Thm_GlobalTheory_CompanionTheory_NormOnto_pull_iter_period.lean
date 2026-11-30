-- Prove2me | Theorems.hex_e6.hex_1e.Thm_GlobalTheory_CompanionTheory_NormOnto_pull_iter_period
-- name    : GlobalTheory.CompanionTheory.NormOnto.pull_iter_period
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:16:21.208298+00:00
-- url     : https://prove2.me/theorems/e61ec786-a9ae-4fbc-82f4-e228f9932239
-- title:
--   Norm Onto: pull iter period
-- statement:
--   The Norm Onto construction uses the pull iter period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapFirstProperty.lean#L82-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapFirstProperty.lean#L82-L86

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_0a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapFirstProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormOnto
variable {B : Type*} [CommRing B]

theorem GlobalTheory.CompanionTheory.NormOnto.pull_iter_period (T : RingAut B) (ℓ : ℕ) (hT : T ^ ℓ = 1) (I : Ideal B) :
    (pull T)^[ℓ] I = I := by sorry
