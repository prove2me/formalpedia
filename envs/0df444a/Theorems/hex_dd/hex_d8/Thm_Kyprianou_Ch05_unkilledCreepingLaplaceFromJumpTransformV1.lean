-- Prove2me | Theorems.hex_dd.hex_d8.Thm_Kyprianou_Ch05_unkilledCreepingLaplaceFromJumpTransformV1
-- name    : Kyprianou.Ch05.unkilledCreepingLaplaceFromJumpTransformV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:11:29.006831+00:00
-- url     : https://prove2.me/theorems/ddd8fbef-5801-4f37-86ae-b6f87c579617
-- title:
--   Integrated creeping probability follows from the full mass balance and the jump transform
-- statement:
--   Integrated creeping probability follows from the full mass balance and the jump transform
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.unkilledCreepingLaplaceFromJumpTransformV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (h1 : 0 < Phi 1) (q : Real) (hq : 0 < q) :
    IntegrableOn (fun x => Real.exp (-q*x)*creepingProbability P Y death x) (Ioi 0) ∧
      (∫ x in Ioi (0 : Real), Real.exp (-q*x)*creepingProbability P Y death x) =
        d/Phi q := by sorry
