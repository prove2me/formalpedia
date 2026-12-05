-- Prove2me | Theorems.hex_f5.hex_fb.Thm_Kyprianou_Ch08_StageB_sourceGridAndIntervalOccupationBothOrders
-- name    : Kyprianou.Ch08.StageB.sourceGridAndIntervalOccupationBothOrders
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T14:04:58.296036+00:00
-- url     : https://prove2.me/theorems/f5fb71da-2e1f-5d77-94ba-08f0cb6da795
-- title:
--   Original-law Tonelli for impulse and ordinary first occupation
-- statement:
--   Both the grid killed occupation and the first ordinary interval occupation have matching time-outer and path-outer nonnegative integral forms on the original Levy source.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_a8.hex_dd.Def_Kyprianou_Ch08_SupImpulseRenewalCore
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_4c.hex_2f.Thm_Kyprianou_Ch08_StageB_impulseReserveAndRuinJoint
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_5c.hex_9a.Thm_Kyprianou_Ch08_StageB_jointlyMeasurableWeightedKilledOccupationV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology Classical

theorem Kyprianou.Ch08.StageB.sourceGridAndIntervalOccupationBothOrders (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (q x a d c : ℝ) (hd : 0 < d) :
    let K (C : ℝ≥0∞) (R : ℝ≥0 → ℝ) := ∫⁻ t : ℝ≥0,
      if (t : ℝ≥0∞) < C ∧ c ≤ R t then ENNReal.ofReal (Real.exp (-q * (t : ℝ))) else 0
      ∂positiveTimeLebesgue
    let B := shifted D.X (a-x)
    let L (w : Ω) := min (tauMinus B 0 w) (tauPlus B (a+d) w)
    let F (w : Ω) := supImpulseRuin D.X x a d w
    let V := supImpulseReserve D.X x a d
    let S (C : Ω → WithTop ℝ≥0) (R : ℝ≥0 → Ω → ℝ) := ∫⁻ t : ℝ≥0,
      ENNReal.ofReal (Real.exp (-q * (t : ℝ))) * P {w | (t : WithTop ℝ≥0) < C w ∧ c ≤ R t w}
      ∂positiveTimeLebesgue
    (∫⁻ w, K (F w) (fun t => V t w) ∂P) = S F V ∧
    (∫⁻ w, K (L w) (fun t => B t w) ∂P) = S L B := by sorry
