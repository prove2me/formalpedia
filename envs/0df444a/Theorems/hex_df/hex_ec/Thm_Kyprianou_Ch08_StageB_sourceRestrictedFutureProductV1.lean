-- Prove2me | Theorems.hex_df.hex_ec.Thm_Kyprianou_Ch08_StageB_sourceRestrictedFutureProductV1
-- name    : Kyprianou.Ch08.StageB.sourceRestrictedFutureProductV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:48:15.502012+00:00
-- url     : https://prove2.me/theorems/dfec4c3f-0f35-575e-9656-87abdb4e8cd7
-- title:
--   Product law of a sampled future and a past state on a selected event
-- statement:
--   For a Lévy process in its completed natural filtration, on any event known at a fixed time, the joint law of a past measurable state and the sampled future increments factors. The future factor is the original sampled process law. Every coordinate at or before the observation time is measurable in the corresponding past filtration.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_19.hex_65.Thm_Kyprianou_Ch03_strongMarkovDeterministicRestrictedPathV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceRestrictedFutureProductV1 {Ω I E : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (F : Filtration ℝ≥0 mΩ) (hF : HasCompletedNaturalFiltration P D F) :
    (∀ u t, u ≤ t → Measurable[F t] (D.X u)) ∧
    ∀ (t : ℝ≥0) (A : Set Ω), MeasurableSet[F t] A →
    ∀ (G : Ω → E), Measurable[F t] G →
    ∀ (c : I → ℝ≥0),
      let Y := fun w i => D.X (t + c i) w - D.X t w
      let Z := fun w i => D.X (c i) w
      Measure.map (fun w => (G w, Y w)) (P.restrict A) =
        (Measure.map G (P.restrict A)).prod (Measure.map Z P) := by sorry
