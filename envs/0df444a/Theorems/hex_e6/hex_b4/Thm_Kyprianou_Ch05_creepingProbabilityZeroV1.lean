-- Prove2me | Theorems.hex_e6.hex_b4.Thm_Kyprianou_Ch05_creepingProbabilityZeroV1
-- name    : Kyprianou.Ch05.creepingProbabilityZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:14:11.556932+00:00
-- url     : https://prove2.me/theorems/e6b49015-6612-4514-a271-16eeb0c25dcd
-- title:
--   creepingProbabilityZeroV1
-- statement:
--   Strict increase of infinite-activity paths gives a zero strict passage clock at level zero, and survival at zero has probability one.
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.creepingProbabilityZeroV1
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
    (hInfinite : Pi (Set.Ioi (0 : Real)) = ⊤) :
    creepingProbability P Y death 0 = 1 := by sorry
