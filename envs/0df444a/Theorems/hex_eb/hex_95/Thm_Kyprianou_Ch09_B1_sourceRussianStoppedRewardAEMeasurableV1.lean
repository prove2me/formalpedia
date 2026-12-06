-- Prove2me | Theorems.hex_eb.hex_95.Thm_Kyprianou_Ch09_B1_sourceRussianStoppedRewardAEMeasurableV1
-- name    : Kyprianou.Ch09.B1.sourceRussianStoppedRewardAEMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:19:12.68132+00:00
-- url     : https://prove2.me/theorems/eb95d2e6-e6a4-5a63-a071-8b641d90bbac
-- title:
--   Measurability of the actual source Russian payoff
-- statement:
--   In the completed source filtration for a bounded-variation process, the discounted Russian gain at a genuine stopping time is almost everywhere measurable.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Theorems.hex_6d.hex_af.Thm_Kyprianou_Ch08_StageB_borelInfimumReflectedStateFromDenseSamplesV1
import Theorems.hex_2d.hex_99.Thm_Kyprianou_Ch08_StageB_borelRightContinuousEvaluationFromDenseSamplesV1
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology Pointwise Classical
open Kyprianou.Ch09.B1 Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- The actual stopped Russian reward is almost everywhere measurable in
the completed source filtration, using a Borel reconstruction of the
right-continuous observed running maximum from countably many samples. -/

theorem Kyprianou.Ch09.B1.sourceRussianStoppedRewardAEMeasurableV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ) (q x : ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (hx : 0 ≤ x) (τ : Ω → WithTop ℝ≥0) (hτ : AdmissibleStop F τ) :
    AEMeasurable (russianGain X q x τ) P := by sorry
