-- Prove2me | Theorems.hex_ed.hex_ce.Thm_Kyprianou_Ch05_creepingProbabilityZeroPositiveDriftV1
-- name    : Kyprianou.Ch05.creepingProbabilityZeroPositiveDriftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:03:46.179567+00:00
-- url     : https://prove2.me/theorems/edcec770-38d7-5116-9362-55b204cc1788
-- title:
--   creepingProbabilityZeroPositiveDriftV1
-- statement:
--   Strict increase makes the zero passage clock zero on the survival event.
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

theorem Kyprianou.Ch05.creepingProbabilityZeroPositiveDriftV1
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
    (hd : 0 < d) :
    creepingProbability P Y death 0 = 1 := by sorry
