-- Prove2me | Theorems.hex_fe.hex_d7.Thm_GlobalTheory_tensor_isLocalRing_of_unique_prime_over
-- name    : GlobalTheory.tensor_isLocalRing_of_unique_prime_over
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:45:31.144207+00:00
-- url     : https://prove2.me/theorems/fed768cc-0ded-5972-bc0d-b8ac362d065e
-- title:
--   Global Theory: tensor is Local Ring of unique prime over
-- statement:
--   The Global Theory construction uses the tensor is Local Ring of unique prime over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorIsLocalRingOfUniquePrimeOver.lean#L8-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorIsLocalRingOfUniquePrimeOver.lean#L8-L109

import Mathlib
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_77.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIsLocalRingOfUniquePrimeOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.tensor_isLocalRing_of_unique_prime_over : ∀ (P T L : Type) [CommRing P] [CommRing T] [CommRing L] [Algebra P T] [Algebra P L] [IsLocalRing L] [Algebra.IsIntegral P T] (𝔐 : Ideal T) [𝔐.IsPrime],
    𝔐.comap (algebraMap P T) = (maximalIdeal L).comap (algebraMap P L) →
    (∀ 𝔔 : Ideal T, 𝔔.IsPrime → 𝔔.comap (algebraMap P T) = (maximalIdeal L).comap (algebraMap P L) → 𝔔 = 𝔐) →
    (∀ y : L, ∃ a : P, y - algebraMap P L a ∈ maximalIdeal L) →
    IsLocalRing (TensorProduct P T L) := by sorry
