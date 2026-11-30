-- Prove2me | Theorems.hex_f8.hex_c8.Thm_GlobalTheory_T_valuation_mul_le_one_of_trace_approxIdempotent_integral
-- name    : GlobalTheory.T.valuation_mul_le_one_of_trace_approxIdempotent_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:37:52.7498+00:00
-- url     : https://prove2.me/theorems/f8c84c84-6e36-59f9-a4c2-5a151d41df80
-- title:
--   T: valuation mul le one of trace approx Idempotent integral
-- statement:
--   The T construction uses the valuation mul le one of trace approx Idempotent integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValuationMulLeOneOfTraceApproxIdempotentIntegralStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValuationMulLeOneOfTraceApproxIdempotentIntegralStatement.lean#L7-L8

import Mathlib
import Definitions.hex_14.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationMulLeOneOfTraceApproxIdempotentIntegral
import Mathlib
import Definitions.hex_19.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationMulLeOneOfTraceApproxIdempotentIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.valuation_mul_le_one_of_trace_approxIdempotent_integral : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (la : HeightOneSpectrum (𝓞 L)) (p : HeightOneSpectrum (𝓞 K)), la.asIdeal.under (𝓞 K) = p.asIdeal → ∀ y : L, (∃ N : ℕ, ∀ b : 𝓞 L, (∀ la' : HeightOneSpectrum (𝓞 L), la' ≠ la → la'.asIdeal.under (𝓞 K) = p.asIdeal → b ∈ la'.asIdeal ^ N) → p.valuation K (Algebra.trace K L ((b : L) * y)) ≤ 1) → ∀ d ∈ differentIdeal (𝓞 K) (𝓞 L), la.valuation L (y * (d : L)) ≤ 1 := by sorry
