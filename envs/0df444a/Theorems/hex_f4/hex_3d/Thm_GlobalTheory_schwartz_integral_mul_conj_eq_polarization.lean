-- Prove2me | Theorems.hex_f4.hex_3d.Thm_GlobalTheory_schwartz_integral_mul_conj_eq_polarization
-- name    : GlobalTheory.schwartz_integral_mul_conj_eq_polarization
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:30.907227+00:00
-- url     : https://prove2.me/theorems/f43d557c-3396-5917-b0d6-7f891e6d505e
-- title:
--   Global Theory: schwartz integral mul conj eq polarization
-- statement:
--   The Global Theory construction uses the schwartz integral mul conj eq polarization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchwartzIsometryInnerProductEq.lean#L21-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchwartzIsometryInnerProductEq.lean#L21-L37

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_21.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzIsometryInnerProductEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.schwartz_integral_mul_conj_eq_polarization {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] (u v : SchwartzMap V ℂ) :
    ∫ x, u x * starRingEnd ℂ (v x) ∂μ = (1 / 4 : ℂ) * ∑ k ∈ Finset.range 4,
      Complex.I ^ k * ((∫ x, ‖(u + (Complex.I ^ k) • v) x‖ ^ 2 ∂μ : ℝ) : ℂ) := by sorry
