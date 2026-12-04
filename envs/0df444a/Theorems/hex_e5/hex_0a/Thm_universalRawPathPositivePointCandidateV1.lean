-- Prove2me | Theorems.hex_e5.hex_0a.Thm_universalRawPathPositivePointCandidateV1
-- name    : universalRawPathPositivePointCandidateV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:21:28.491102+00:00
-- url     : https://prove2.me/theorems/e50ade96-2e77-54c7-9c51-7c17abdc20f8
-- title:
--   A universal jointly measurable candidate for strictly positive real point hitting
-- statement:
--   Rational delayed-open tests define a jointly measurable candidate of a real level and a raw function. On right-continuous paths it is no later than each strictly positive contact time. On any real Lévy process with its complete right-continuous natural filtration it agrees almost surely with the closed strictly positive first hit time for each fixed level.
-- source:
--   Bretagnolle (1971), Theorems 1–3, supporting Kyprianou Chapter 7.

import Mathlib
import Theorems.hex_84.hex_ef.Thm_Kyprianou_Ch03_delayedOpenHitStoppingV1
import Theorems.hex_aa.hex_5e.Thm_Kyprianou_Ch03_closedHitDelayedApproxAEEqV1
import Theorems.hex_57.hex_2a.Thm_positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_56.hex_7f.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime_of_isClosed
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem universalRawPathPositivePointCandidateV1 :
    ∃ T : ℝ × (NNReal → ℝ) → WithTop NNReal, Measurable T ∧
      (∀ (x : ℝ) (f : NNReal → ℝ),
        (∀ t, ContinuousWithinAt f (Ici t) t) →
        ∀ t : NNReal, 0 < t → f t = x → T (x,f) ≤ (t : WithTop NNReal)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
        (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
        (X : NNReal → Ω → ℝ)
        (hX : IsLevyProcess X P)
        (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F) (hFC : F.IsRightContinuous)
        (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
        (x : ℝ), ∀ᵐ w ∂P, T (x,fun u => X u w) = Kyprianou.Ch03.firstHittingTime X {x} w := by sorry
