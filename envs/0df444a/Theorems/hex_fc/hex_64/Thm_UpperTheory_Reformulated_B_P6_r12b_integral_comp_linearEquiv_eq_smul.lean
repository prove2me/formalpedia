-- Prove2me | Theorems.hex_fc.hex_64.Thm_UpperTheory_Reformulated_B_P6_r12b_integral_comp_linearEquiv_eq_smul
-- name    : UpperTheory.Reformulated.B.P6.r12b.integral_comp_linearEquiv_eq_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:19:19.395422+00:00
-- url     : https://prove2.me/theorems/fc6450bc-f68f-5e9c-8990-f004423d90fc
-- title:
--   r12b: integral comp linear Equiv eq smul
-- statement:
--   The r12b construction uses the integral comp linear Equiv eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SchwartzBilinear/ExistsEquivInnerOfNondegenerate.lean#L6-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SchwartzBilinear/ExistsEquivInnerOfNondegenerate.lean#L6-L18

import Mathlib
import Definitions.hex_28.hex_87.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_ExistsEquivInnerOfNondegenerate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Reformulated UpperTheory.Reformulated.B UpperTheory.Reformulated.B.P6 UpperTheory.Reformulated.B.P6.r12b
open FourierTransform MeasureTheory Complex Real Module

theorem UpperTheory.Reformulated.B.P6.r12b.integral_comp_linearEquiv_eq_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : V ≃L[ℝ] E) :
    ∃ c : NNReal, ∀ F : E → ℂ, ∫ v, F (e v) ∂μ = c • ∫ w, F w := by sorry
