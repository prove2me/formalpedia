-- Prove2me | Theorems.hex_f7.hex_6f.Thm_GlobalTheory_T_valuation_eq_exp_neg_of_pow_eq_span_singleton
-- name    : GlobalTheory.T.valuation_eq_exp_neg_of_pow_eq_span_singleton
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:38:55.595806+00:00
-- url     : https://prove2.me/theorems/f76f2b63-3c2e-5de2-a76a-708c32e4d9e5
-- title:
--   T: valuation eq exp neg of pow eq span singleton
-- statement:
--   The T construction uses the valuation eq exp neg of pow eq span singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuationOfGeneratorOfPowStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuationOfGeneratorOfPowStatement.lean#L6-L7

import Mathlib
import Definitions.hex_4e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuationOfGeneratorOfPow
import Mathlib
import Definitions.hex_67.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuationOfGeneratorOfPowStatement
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

theorem GlobalTheory.T.valuation_eq_exp_neg_of_pow_eq_span_singleton : ∀ (K : Type) [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) (n : ℕ) (π : 𝓞 K), 𝔭.asIdeal ^ n = Ideal.span {π} → 𝔭.valuation K (π : K) = WithZero.exp (-(n : ℤ)) := by sorry
