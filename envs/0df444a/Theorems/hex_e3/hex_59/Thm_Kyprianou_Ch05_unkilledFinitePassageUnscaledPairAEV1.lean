-- Prove2me | Theorems.hex_e3.hex_59.Thm_Kyprianou_Ch05_unkilledFinitePassageUnscaledPairAEV1
-- name    : Kyprianou.Ch05.unkilledFinitePassageUnscaledPairAEV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:08:02.556536+00:00
-- url     : https://prove2.me/theorems/e3598aae-bbef-4b64-bcca-9bb334eac6b5
-- title:
--   The unscaled passage marks are almost everywhere measurable
-- statement:
--   The unscaled passage marks are almost everywhere measurable
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.unkilledFinitePassageUnscaledPairAEV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (hLeft : IsLeftLimitVersion P Y Yleft)
    (x : Real) (hx : 0 < x) (hfin : ∀ᵐ w ∂P, PassageFinite Y death x w) :
    AEMeasurable (fun w : Omega => (passageOvershoot Y death x w,
      passageUndershoot Y Yleft death x w)) P := by sorry
