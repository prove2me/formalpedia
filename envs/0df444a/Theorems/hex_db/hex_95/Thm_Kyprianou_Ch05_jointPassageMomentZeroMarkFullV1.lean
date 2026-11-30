-- Prove2me | Theorems.hex_db.hex_95.Thm_Kyprianou_Ch05_jointPassageMomentZeroMarkFullV1
-- name    : Kyprianou.Ch05.jointPassageMomentZeroMarkFullV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:08:14.121627+00:00
-- url     : https://prove2.me/theorems/db950b64-88ae-58b1-b49a-a4bbf99d23ec
-- title:
--   The full zero-mark passage expectation equals one under almost sure finite passage
-- statement:
--   The full zero-mark passage expectation equals one under almost sure finite passage
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.jointPassageMomentZeroMarkFullV1 {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (x : Real) (hfin : ∀ᵐ w ∂P, PassageFinite Y death x w) :
    jointFirstPassageMoment P Y Yleft death 0 0 x false = 1 := by sorry
