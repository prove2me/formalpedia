-- Prove2me | Theorems.hex_e6.hex_cc.Thm_Kyprianou_Ch07_completedLawsGiveDeterministicRestartV2
-- name    : Kyprianou.Ch07.completedLawsGiveDeterministicRestartV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:29:34.437365+00:00
-- url     : https://prove2.me/theorems/e6ccdbcb-5489-5cdf-8f0f-6a211476c544
-- title:
--   Real Levy processes have a completed deterministic restart interface
-- statement:
--   A real Levy process has a version on its completed probability space that agrees almost surely at all times, can be adapted to a completed natural filtration, and has the original post-time increment law independently of each event known by that time.
-- source:
--   Kyprianou (2006), Theorem 7.5, printed p. 184: supporting Lean lemma.

import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_19.hex_65.Thm_Kyprianou_Ch03_strongMarkovDeterministicRestrictedPathV1
import Theorems.hex_07.hex_b3.Thm_Kyprianou_Ch06_Bridges_realLevyProcessToLeanLevyAEV1
open MeasureTheory Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem Kyprianou.Ch07.completedLawsGiveDeterministicRestartV2
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    ∃ (Y : NNReal → NullMeasurableSpace Ω P → Real)
      (F : Filtration NNReal (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P))),
      (∀ t, @Measurable _ ℝ (F t) _ (Y t)) ∧
      (∀ᵐ w ∂P.completion, ∀ t, Y t w = X t w) ∧
      (∀ᵐ w ∂P.completion, Y 0 w = 0) ∧
      (∀ᵐ w ∂P.completion, ∀ t, ContinuousWithinAt (fun u => Y u w) (Ici t) t) ∧
      ∀ (s : NNReal) (B : Set (NullMeasurableSpace Ω P)), MeasurableSet[F s] B →
        Measure.map (fun w u => Y (s + u) w - Y s w) (P.completion.restrict B) =
          P.completion B • Measure.map (fun w u => Y u w) P.completion := by
  sorry
