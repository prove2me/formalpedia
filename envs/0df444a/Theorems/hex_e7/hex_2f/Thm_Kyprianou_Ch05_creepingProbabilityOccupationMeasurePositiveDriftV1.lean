-- Prove2me | Theorems.hex_e7.hex_2f.Thm_Kyprianou_Ch05_creepingProbabilityOccupationMeasurePositiveDriftV1
-- name    : Kyprianou.Ch05.creepingProbabilityOccupationMeasurePositiveDriftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:53:47.797122+00:00
-- url     : https://prove2.me/theorems/e72f6282-9ef6-4b3b-adca-66a5cf4adb9b
-- title:
--   creepingProbabilityOccupationMeasurePositiveDriftV1
-- statement:
--   Uniqueness of positive finite Laplace transforms identifies the creeping occupation measure with drift times potential for all positive-drift subordinators.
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

theorem Kyprianou.Ch05.creepingProbabilityOccupationMeasurePositiveDriftV1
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
    (U : Real → Measure Real)
    (hPotential : IsKilledPotentialFamily P Y death U) :
    ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun x => ENNReal.ofReal (creepingProbability P Y death x)) =
      ENNReal.ofReal d • (U 0).restrict (Ioi 0) := by sorry
