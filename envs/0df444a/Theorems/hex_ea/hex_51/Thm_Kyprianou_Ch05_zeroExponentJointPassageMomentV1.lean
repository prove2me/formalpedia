-- Prove2me | Theorems.hex_ea.hex_51.Thm_Kyprianou_Ch05_zeroExponentJointPassageMomentV1
-- name    : Kyprianou.Ch05.zeroExponentJointPassageMomentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:34:11.861798+00:00
-- url     : https://prove2.me/theorems/ea51f5c3-1f6c-447c-8894-97ea6f581b1d
-- title:
--   All finite passage moments vanish for the zero unkilled process
-- statement:
--   All finite passage moments vanish for the zero unkilled process
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.zeroExponentJointPassageMomentV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (Phi : Real → Real) (hKilled : IsKilledSubordinator P Y death 0)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (Yleft : NNReal → Omega → Real) (hzero : Phi 1 = 0)
    (x beta gamma : Real) (hx : 0 < x) (jumpOnly : Bool) :
    jointFirstPassageMoment P Y Yleft death beta gamma x jumpOnly = 0 := by sorry
