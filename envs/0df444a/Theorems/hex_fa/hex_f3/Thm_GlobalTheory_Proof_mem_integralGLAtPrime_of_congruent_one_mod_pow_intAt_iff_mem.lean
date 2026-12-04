-- Prove2me | Theorems.hex_fa.hex_f3.Thm_GlobalTheory_Proof_mem_integralGLAtPrime_of_congruent_one_mod_pow_intAt_iff_mem
-- name    : GlobalTheory.Proof.mem_integralGLAtPrime_of_congruent_one_mod_pow.intAt_iff_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:57:03.341983+00:00
-- url     : https://prove2.me/theorems/faf39d12-b445-5353-abdb-f4e8394678dd
-- title:
--   mem integral GLAt Prime of congruent one mod pow: int At iff mem
-- statement:
--   The mem integral GLAt Prime of congruent one mod pow construction uses the int At iff mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemIntegralGLAtPrimeOfCongruentOneModPow.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemIntegralGLAtPrimeOfCongruentOneModPow.lean#L13-L15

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

theorem GlobalTheory.Proof.mem_integralGLAtPrime_of_congruent_one_mod_pow.intAt_iff_mem (P : HeightOneSpectrum (𝓞 E)) (a : E) :
    IntAt P a ↔ a ∈ (P.valuation E).integer := by sorry
