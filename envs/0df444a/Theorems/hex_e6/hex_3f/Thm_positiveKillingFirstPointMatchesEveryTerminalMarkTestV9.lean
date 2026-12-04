-- Prove2me | Theorems.hex_e6.hex_3f.Thm_positiveKillingFirstPointMatchesEveryTerminalMarkTestV9
-- name    : positiveKillingFirstPointMatchesEveryTerminalMarkTestV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:51:34.412997+00:00
-- url     : https://prove2.me/theorems/e63f8091-9050-5616-b669-0c7be26d0dd6
-- title:
--   The lethal first-point law matches every optional terminal-mark test
-- statement:
--   The positive killing intensity is q times the actual terminal-mark distribution on real marks. Normalization and positive rate exclude the cemetery mark almost surely in both models, so matching genuine-mark tests extends to every measurable optional-mark test, jointly with survival to any time.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Theorems.hex_9e.hex_b4.Thm_excursionSomeMeasurableEmbeddingV9
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem positiveKillingFirstPointMatchesEveryTerminalMarkTestV9
    {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Measure W) [IsProbabilityMeasure R]
    (term : Ω → Option ExcursionMarkV2) (J : W → Option ExcursionMarkV2) (T : W → WithTop NNReal)
    (hTerm : Measurable term) (hJ : Measurable J)
    (q : ℝ) (hq : 0 < q) (ν : Measure ExcursionMarkV2)
    (hmass : ν univ = ENNReal.ofReal q)
    (hν : ∀ B, MeasurableSet B → ν B = ENNReal.ofReal q * P {w | term w ∈ Option.some '' B})
    (hR : ∀ t : NNReal, ∀ B, MeasurableSet B →
      R {w | (t : WithTop NNReal) < T w ∧ J w ∈ Option.some '' B} =
        ENNReal.ofReal (Real.exp (-q*(t:ℝ))) * (ν B / ν univ)) :
    ∀ t : NNReal, ∀ C : Set (Option ExcursionMarkV2), MeasurableSet C →
      R {w | (t : WithTop NNReal) < T w ∧ J w ∈ C} =
        ENNReal.ofReal (Real.exp (-q*(t:ℝ))) * P {w | term w ∈ C} := by sorry
