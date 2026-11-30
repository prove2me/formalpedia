-- Prove2me | Theorems.hex_f3.hex_bb.Thm_GlobalTheory_CompanionTheory_NormOnto_mem_pull_iter
-- name    : GlobalTheory.CompanionTheory.NormOnto.mem_pull_iter
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:16:05.815082+00:00
-- url     : https://prove2.me/theorems/f3bbe7cb-156f-4ec9-9923-e379f67eda01
-- title:
--   Norm Onto: mem pull iter
-- statement:
--   The Norm Onto construction uses the mem pull iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapFirstProperty.lean#L73-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapFirstProperty.lean#L73-L80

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

theorem GlobalTheory.CompanionTheory.NormOnto.mem_pull_iter (T : RingAut B) (i : ℕ) (I : Ideal B) (b : B) :
    b ∈ (pull T)^[i] I ↔ (T ^ i) b ∈ I := by sorry
