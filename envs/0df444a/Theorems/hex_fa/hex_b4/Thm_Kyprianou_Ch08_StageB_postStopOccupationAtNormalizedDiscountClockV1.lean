-- Prove2me | Theorems.hex_fa.hex_b4.Thm_Kyprianou_Ch08_StageB_postStopOccupationAtNormalizedDiscountClockV1
-- name    : Kyprianou.Ch08.StageB.postStopOccupationAtNormalizedDiscountClockV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:34:48.011913+00:00
-- url     : https://prove2.me/theorems/fab420a2-19da-5498-adde-8ff1b1c643dd
-- title:
--   Post-stop occupation at a normalized discount clock
-- statement:
--   For a measurable time-dependent process, occupation after an extended stop under a normalized exponential time law is the later-path occupation under the original law, weighted by the discount at the stop. An infinite stop contributes zero.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_0a.hex_3f.Thm_Kyprianou_Ch08_StageB_translateDiscountedPositiveTimeIntegralV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.postStopOccupationAtNormalizedDiscountClockV1 {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (q : ℝ)
    (hν : ∀ g : ℝ≥0 → ℝ≥0∞, Measurable g →
      (∫⁻ t, g t ∂ν) = ENNReal.ofReal q * ∫⁻ t : ℝ≥0,
        ENNReal.ofReal (Real.exp (-q * (t : ℝ))) * g t ∂positiveTimeLebesgue)
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ)
    (Y Z : ℝ≥0 → Ω → E) (hY : Measurable (Function.uncurry Y))
    (A : Set E) (hA : MeasurableSet A)
    (hPost : ∀ᵐ ω ∂P,
      Measurable (fun s => Z s ω) ∧
        ∀ r : ℝ≥0, τ ω = (r : WithTop ℝ≥0) → ∀ s, Y (r+s) ω = Z s ω) :
    (∫⁻ t, P {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ Y t ω ∈ A} ∂ν) =
      ∫⁻ ω, ENNReal.ofReal (discountedAt q (τ ω)) * ν {s | Z s ω ∈ A} ∂P := by sorry
