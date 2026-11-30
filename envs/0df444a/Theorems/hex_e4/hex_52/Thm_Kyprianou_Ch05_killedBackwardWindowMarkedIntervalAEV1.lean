-- Prove2me | Theorems.hex_e4.hex_52.Thm_Kyprianou_Ch05_killedBackwardWindowMarkedIntervalAEV1
-- name    : Kyprianou.Ch05.killedBackwardWindowMarkedIntervalAEV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:01:14.056694+00:00
-- url     : https://prove2.me/theorems/e4520db6-e69c-4d1d-93e4-27052b04d7e8
-- title:
--   killedBackwardWindowMarkedIntervalAEV1
-- statement:
--   Use the marked-window equivalence and nonnegative overshoot to include the lower endpoint in the stopped mark.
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

theorem Kyprianou.Ch05.killedBackwardWindowMarkedIntervalAEV1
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
    (hInfinite : Pi (Set.Ioi (0 : Real)) = ⊤)
    (r x : ℝ) (hr : 0 < r) :
    {w | ∃ s : NNReal, (s : WithTop NNReal) < death w ∧ r ≤ Y s w ∧ Y s w < x} =ᵐ[P]
      {w | PassageFinite Y death r w ∧ Y (passageFiniteTime Y death r w) w ∈ Ico r x} := by sorry
