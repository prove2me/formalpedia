-- Prove2me | Theorems.hex_dc.hex_07.Thm_GlobalTheory_T_schwartz_integral_eq_of_derivs
-- name    : GlobalTheory.T.schwartz_integral_eq_of_derivs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:35:16.085498+00:00
-- url     : https://prove2.me/theorems/dc07c0cf-e803-46a5-a077-67e3c3790b9f
-- title:
--   T: schwartz integral eq of derivs
-- statement:
--   The T construction uses the schwartz integral eq of derivs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzIntegralEqOfDerivsStatement.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzIntegralEqOfDerivsStatement.lean#L7-L13

import Mathlib
import Definitions.hex_ad.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfDerivs
import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_4b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfDerivsStatement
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

theorem GlobalTheory.T.schwartz_integral_eq_of_derivs : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Type} [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P]
    (μ : Measure P) [IsFiniteMeasureOnCompacts μ]
    (G : P → SchwartzMap V ℂ), Continuous G → ∀ (C : Set P), IsCompact C → (∀ p ∉ C, G p = 0) →
    ∀ (S : SchwartzMap V ℂ), (∀ (n : ℕ) (x : V), iteratedFDeriv ℝ n S x = ∫ p, iteratedFDeriv ℝ n (G p) x ∂μ) →
    ∀ (l : SchwartzMap V ℂ →L[ℂ] ℂ), l S = ∫ p, l (G p) ∂μ := by sorry
