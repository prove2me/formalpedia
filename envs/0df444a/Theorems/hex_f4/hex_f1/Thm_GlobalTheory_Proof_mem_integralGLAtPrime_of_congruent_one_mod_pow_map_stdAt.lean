-- Prove2me | Theorems.hex_f4.hex_f1.Thm_GlobalTheory_Proof_mem_integralGLAtPrime_of_congruent_one_mod_pow_map_stdAt
-- name    : GlobalTheory.Proof.mem_integralGLAtPrime_of_congruent_one_mod_pow.map_stdAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:00:16.901376+00:00
-- url     : https://prove2.me/theorems/f4f1d9f7-0c04-5115-9bfe-57618fc9f073
-- title:
--   mem integral GLAt Prime of congruent one mod pow: map std At
-- statement:
--   The mem integral GLAt Prime of congruent one mod pow construction uses the map std At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemIntegralGLAtPrimeOfCongruentOneModPow.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemIntegralGLAtPrimeOfCongruentOneModPow.lean#L50-L56

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9d.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralPowerExpansion
import Definitions.hex_43.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntegralGLAtPrimeOfCongruentOneModPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.mem_integralGLAtPrime_of_congruent_one_mod_pow
open Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.Proof.mem_integralGLAtPrime_of_congruent_one_mod_pow.map_stdAt (P : HeightOneSpectrum (𝓞 E)) {n : ℕ} (f : Sp E n →ₗ[E] Sp E n)
    (hf : ∀ a b, IntAt P (LinearMap.toMatrix' f a b)) {x : Sp E n} (hx : x ∈ stdAt E n P) :
    f x ∈ stdAt E n P := by sorry
