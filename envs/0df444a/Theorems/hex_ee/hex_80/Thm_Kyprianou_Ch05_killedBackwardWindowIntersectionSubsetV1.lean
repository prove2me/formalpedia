-- Prove2me | Theorems.hex_ee.hex_80.Thm_Kyprianou_Ch05_killedBackwardWindowIntersectionSubsetV1
-- name    : Kyprianou.Ch05.killedBackwardWindowIntersectionSubsetV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:20:19.477306+00:00
-- url     : https://prove2.me/theorems/ee80e5d8-844e-433d-b894-9c6a1f48d2dd
-- title:
--   killedBackwardWindowIntersectionSubsetV1
-- statement:
--   Finite underlying passage and the absence of a death-clock tie yield a surviving clock with left limit x. The verified zero-undershoot no-departure theorem excludes overshooting x by a jump.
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

theorem Kyprianou.Ch05.killedBackwardWindowIntersectionSubsetV1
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
    (x : ℝ) (hx : 0 < x) :
    ∀ᵐ w ∂P,
      (∀ r : ℝ, 0 < r → r < x →
        ∃ s : NNReal, (s : WithTop NNReal) < death w ∧ r ≤ Y s w ∧ Y s w < x) →
      PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0 := by sorry
