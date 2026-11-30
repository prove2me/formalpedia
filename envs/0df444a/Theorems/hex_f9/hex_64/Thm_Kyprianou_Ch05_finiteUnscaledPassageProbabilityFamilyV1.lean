-- Prove2me | Theorems.hex_f9.hex_64.Thm_Kyprianou_Ch05_finiteUnscaledPassageProbabilityFamilyV1
-- name    : Kyprianou.Ch05.finiteUnscaledPassageProbabilityFamilyV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:12:58.829501+00:00
-- url     : https://prove2.me/theorems/f9646def-e588-4609-8bb4-a548691c7753
-- title:
--   Unscaled finite-mean passage laws form probability measures
-- statement:
--   The almost surely finite passage pair of an unkilled finite-positive-mean subordinator defines a probability law at each positive level, whose test integrals equal the passage expectation.
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.finiteUnscaledPassageProbabilityFamilyV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ w, Y 1 w ∂P) :
    ∃ M : Real → ProbabilityMeasure (Real × Real),
      ∀ x : Real, 0 < x →
        ((M x : Measure (Real × Real)) = Measure.map
          (fun w : Omega => (passageOvershoot Y death x w,
            passageUndershoot Y Yleft death x w)) P) ∧
        (∀ f : Real × Real → Real, IsBoundedContinuousTest f →
          (∫ z, f z ∂(M x : Measure (Real × Real))) =
            passageTestExpectation P Y Yleft death x f) := by sorry
