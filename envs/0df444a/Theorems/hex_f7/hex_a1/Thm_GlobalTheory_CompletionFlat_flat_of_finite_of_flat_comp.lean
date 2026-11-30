-- Prove2me | Theorems.hex_f7.hex_a1.Thm_GlobalTheory_CompletionFlat_flat_of_finite_of_flat_comp
-- name    : GlobalTheory.CompletionFlat.flat_of_finite_of_flat_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:31:33.691804+00:00
-- url     : https://prove2.me/theorems/f7a1cd01-47fa-4ea1-b811-5679775f0a49
-- title:
--   Completion Flat: flat of finite of flat comp
-- statement:
--   The Completion Flat construction uses the flat of finite of flat comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlatOfCompletionFlat.lean#L8-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlatOfCompletionFlat.lean#L8-L86

import Mathlib
import Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNoetherianRingAdicCompletionOfNoetherian
import Definitions.hex_64.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatOfCompletionFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.CompletionFlat

theorem GlobalTheory.CompletionFlat.flat_of_finite_of_flat_comp : ∀ {A R : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing R] (ψ : AdicCompletion (maximalIdeal A) A →+* R), ψ.Finite →
    (ψ.comp (algebraMap A (AdicCompletion (maximalIdeal A) A))).Flat → ψ.Flat := by sorry
