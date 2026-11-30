-- Prove2me | Theorems.hex_fc.hex_c2.Thm_Kyprianou_Ch05_stablePositivePassageMassOneV1
-- name    : Kyprianou.Ch05.stablePositivePassageMassOneV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:20:03.146257+00:00
-- url     : https://prove2.me/theorems/fcc207be-e498-5d93-be48-6268367a7e1e
-- title:
--   Stable passage event with positive overshoot and undershoot has mass one
-- statement:
--   Stable passage event with positive overshoot and undershoot has mass one
-- source:
--   Kyprianou (2006), Exercise 5.6

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.stablePositivePassageMassOneV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (alpha : Real) (hAlpha : 0 < alpha ∧ alpha < 1)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hStablePhi : ∀ theta : Real, 0 ≤ theta → Phi theta = theta ^ alpha)
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (x : Real) (hx : 0 < x) :
    positiveJointPassageLaw P Y Yleft death x (Ioi 0) (Ioc 0 x) = 1 := by sorry
