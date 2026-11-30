-- Prove2me | Theorems.hex_e8.hex_cc.Thm_GlobalTheory_trait_unramified_of_prime_below
-- name    : GlobalTheory.trait_unramified_of_prime_below
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:42:48.470511+00:00
-- url     : https://prove2.me/theorems/e8ccc715-4f5a-4a03-a30a-7f5b29d4e378
-- title:
--   Global Theory: trait unramified of prime below
-- statement:
--   The Global Theory construction uses the trait unramified of prime below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvrMapOfCodimOnePrime.lean#L6-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvrMapOfCodimOnePrime.lean#L6-L52

import Mathlib
import Definitions.hex_04.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrMapOfCodimOnePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.trait_unramified_of_prime_below : ∀ {A R W : Type} [CommRing A] [CommRing R] [IsDomain R] [CommRing W] [IsDomain W] [IsLocalRing W] (φ : A →+* R) (Q : Ideal R) [Q.IsPrime], IsDiscreteValuationRing (Localization.AtPrime Q) → (Q.comap φ).map ((algebraMap R (Localization.AtPrime Q)).comp φ) = maximalIdeal (Localization.AtPrime Q) → ∀ (ϖ : W), Irreducible ϖ → maximalIdeal W = Ideal.span {ϖ} → ∀ g : R →+* W, (∀ r, r ∉ Q → IsUnit (g r)) → (∃ π ∈ Q, Associated (g π) ϖ) → (Q.comap φ).map (g.comp φ) = maximalIdeal W ∧ (maximalIdeal W).comap g = Q := by sorry
