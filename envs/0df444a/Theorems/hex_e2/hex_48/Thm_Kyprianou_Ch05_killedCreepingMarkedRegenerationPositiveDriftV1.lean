-- Prove2me | Theorems.hex_e2.hex_48.Thm_Kyprianou_Ch05_killedCreepingMarkedRegenerationPositiveDriftV1
-- name    : Kyprianou.Ch05.killedCreepingMarkedRegenerationPositiveDriftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:03:46.655401+00:00
-- url     : https://prove2.me/theorems/e24860da-0f1a-5b7b-adbd-7202a0d3b171
-- title:
--   killedCreepingMarkedRegenerationPositiveDriftV1
-- statement:
--   Positive drift ensures strict increase and a finite underlying passage clock, so the marked regeneration theorem applies without an infinite-activity assumption.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), positive drift

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.killedCreepingMarkedRegenerationPositiveDriftV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hd : 0 < d)
    (r : ℝ) (hr : 0 < r) :
    ∃ s : Omega → NNReal,
      (∀ B : Set ℝ, MeasurableSet B →
        P {w | PassageFinite Y death r w ∧ Y (passageFiniteTime Y death r w) w ∈ B} =
        ∫⁻ w, if Y (s w) w ∈ B then ENNReal.ofReal (Real.exp (-eta*(s w : ℝ))) else 0 ∂P) ∧
      (∀ x : ℝ, r ≤ x → ∀ B : Set ℝ, MeasurableSet B → B ⊆ Iio x →
        P {w | PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0 ∧
          PassageFinite Y death r w ∧ Y (passageFiniteTime Y death r w) w ∈ B} =
        ∫⁻ w, if Y (s w) w ∈ B then ENNReal.ofReal (Real.exp (-eta*(s w : ℝ))) *
          ENNReal.ofReal (creepingProbability P Y death (x-Y (s w) w)) else 0 ∂P) := by sorry
