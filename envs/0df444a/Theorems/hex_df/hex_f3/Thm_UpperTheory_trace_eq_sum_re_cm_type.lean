-- Prove2me | Theorems.hex_df.hex_f3.Thm_UpperTheory_trace_eq_sum_re_cm_type
-- name    : UpperTheory.trace_eq_sum_re_cm_type
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:32:41.646051+00:00
-- url     : https://prove2.me/theorems/dff385cb-4657-58e3-b451-725c88210274
-- title:
--   Upper Theory: trace eq sum re cm type
-- statement:
--   The Upper Theory construction uses the trace eq sum re cm type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TraceEqSumReCmType.lean#L3-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TraceEqSumReCmType.lean#L3-L42

import Mathlib
import Definitions.hex_74.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TraceEqSumReCmType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.trace_eq_sum_re_cm_type :
    ∀ {E : Type} [Field E] [NumberField E] {Ψ : Type} [Fintype Ψ] (φ : Ψ → (E →+* ℂ)),
        Function.Injective φ →
        (∀ s : E →+* ℂ, (∃ τ, φ τ = s) ↔ ¬ ∃ τ, φ τ = (starRingEnd ℂ).comp s) →
        ∀ x : E, ((Algebra.trace ℚ E x : ℚ) : ℝ) = ∑ τ, 2 * (φ τ x).re := by sorry
