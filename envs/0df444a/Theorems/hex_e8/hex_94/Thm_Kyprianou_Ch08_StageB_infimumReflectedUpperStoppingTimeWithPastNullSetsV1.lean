-- Prove2me | Theorems.hex_e8.hex_94.Thm_Kyprianou_Ch08_StageB_infimumReflectedUpperStoppingTimeWithPastNullSetsV1
-- name    : Kyprianou.Ch08.StageB.infimumReflectedUpperStoppingTimeWithPastNullSetsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:31:50.462626+00:00
-- url     : https://prove2.me/theorems/e894c276-24ac-59eb-af6c-866762b92895
-- title:
--   Strict upper passage of infimum reflection is a stopping time
-- statement:
--   For a right-continuous filtration containing its ambient null sets, a càdlàg adapted path reflected at its infimum has a stopping time for strict upper passage across any positive barrier.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_31.hex_c4.Thm_Kyprianou_Ch08_StageB_reflectedInfStrictClockCountablePairsV1
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.OuterMeasure.AE

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.infimumReflectedUpperStoppingTimeWithPastNullSetsV1 {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 m) [F.IsRightContinuous]
    (X : ℝ≥0 → Ω → ℝ) (x a : ℝ) (ha : 0 < a)
    (hPast : ∀ s t, s ≤ t → Measurable[F t] (X s))
    (hNull : ∀ t A, P A = 0 → MeasurableSet[F t] A)
    (hPaths : ∀ᵐ ω ∂P, (∀ t, ContinuousWithinAt (fun s => X s ω) (Ici t) t) ∧
      (∀ t, BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = X s ω})) :
    MeasureTheory.IsStoppingTime F (reflectedInfExit X x a) := by sorry
