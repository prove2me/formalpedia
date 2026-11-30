-- Prove2me | Theorems.hex_fc.hex_0f.Thm_P2M_GlobalTheory_T_exists_mem_fractionalIdeal_generator_at_primes_over__d5bc7697f9b5
-- name    : P2M_GlobalTheory_T_exists_mem_fractionalIdeal_generator_at_primes_over__d5bc7697f9b5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:33:48.678895+00:00
-- url     : https://prove2.me/theorems/fc0f64a0-1fd8-4b8e-b525-4b8c346e3ceb
-- title:
--   P2 M Global Theory T exists mem fractional Ideal generator at primes over  d5bc7697f9b5: P2 M Global Theory T exists mem fractional Ideal generator at primes over  d5bc7697f9b5
-- statement:
--   The P2 M Global Theory T exists mem fractional Ideal generator at primes over  d5bc7697f9b5 construction uses the P2 M Global Theory T exists mem fractional Ideal generator at primes over  d5bc7697f9b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMemFractionalIdealGeneratorAtPrimesOverStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMemFractionalIdealGeneratorAtPrimesOverStatement.lean#L5-L6

import Mathlib
import Definitions.hex_27.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMemFractionalIdealGeneratorAtPrimesOver
import Definitions.hex_e4.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMemFractionalIdealGeneratorAtPrimesOverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_mem_fractionalIdeal_generator_at_primes_over__d5bc7697f9b5 : ∀ (E : Type) [Field E] [NumberField E] (c : FractionalIdeal (nonZeroDivisors (𝓞 E)) E), c ≠ 0 → ∀ N : 𝓞 E, N ≠ 0 → ∃ a : E, a ∈ c ∧ ∀ Q : Ideal (𝓞 E), Q.IsMaximal → N ∈ Q → a ∉ (Q : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) * c := by sorry

alias «GlobalTheory».«T».«exists_mem_fractionalIdeal_generator_at_primes_over'» := P2M_GlobalTheory_T_exists_mem_fractionalIdeal_generator_at_primes_over__d5bc7697f9b5
