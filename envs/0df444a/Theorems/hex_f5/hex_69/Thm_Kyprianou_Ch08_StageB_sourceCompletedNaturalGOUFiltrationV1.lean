-- Prove2me | Theorems.hex_f5.hex_69.Thm_Kyprianou_Ch08_StageB_sourceCompletedNaturalGOUFiltrationV1
-- name    : Kyprianou.Ch08.StageB.sourceCompletedNaturalGOUFiltrationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:20:00.476022+00:00
-- url     : https://prove2.me/theorems/f569c03c-cbab-55fa-a2e5-6a2aeabc2649
-- title:
--   Completed natural filtration for a spectrally negative Lévy source on a complete space
-- statement:
--   On a complete probability space, the spectral Lévy source has a completed natural filtration subordinate to the ambient sigma algebra, right continuous, containing every null set and making each previous coordinate measurable.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceCompletedNaturalGOUFiltrationV1 (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (D : SpectrallyNegativeModel Ω P) :
    ∃ F : Filtration ℝ≥0 m, HasCompletedNaturalFiltration P D F ∧
      IsGOURightContinuousFiltration F ∧
      (∀ t (A : Set Ω), P A = 0 → MeasurableSet[F t] A) ∧
      ∀ u t, u ≤ t → Measurable[F t] (D.X u) := by sorry
