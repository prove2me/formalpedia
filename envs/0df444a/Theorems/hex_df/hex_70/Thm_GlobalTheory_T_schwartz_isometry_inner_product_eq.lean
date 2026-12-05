-- Prove2me | Theorems.hex_df.hex_70.Thm_GlobalTheory_T_schwartz_isometry_inner_product_eq
-- name    : GlobalTheory.T.schwartz_isometry_inner_product_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:36:31.202469+00:00
-- url     : https://prove2.me/theorems/df706fad-463b-5866-aa29-40a73123720e
-- title:
--   T: schwartz isometry inner product eq
-- statement:
--   The T construction uses the schwartz isometry inner product eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchwartzIsometryInnerProductEqStatement.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchwartzIsometryInnerProductEqStatement.lean#L7-L10

import Mathlib
import Definitions.hex_21.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzIsometryInnerProductEq
import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_8b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzIsometryInnerProductEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schwartz_isometry_inner_product_eq : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] (T : SchwartzMap V ℂ →ₗ[ℂ] SchwartzMap V ℂ),
    (∀ f, ∫ x, ‖T f x‖ ^ 2 ∂μ = ∫ x, ‖f x‖ ^ 2 ∂μ) →
    ∀ f g : SchwartzMap V ℂ, ∫ x, T f x * starRingEnd ℂ (T g x) ∂μ = ∫ x, f x * starRingEnd ℂ (g x) ∂μ := by sorry
