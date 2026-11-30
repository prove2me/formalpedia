-- Prove2me | Theorems.hex_e0.hex_49.Thm_Kyprianou_Ch05_exercise55OvershootDoubleLaplacePositiveV1
-- name    : Kyprianou.Ch05.exercise55OvershootDoubleLaplacePositiveV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:35:19.416396+00:00
-- url     : https://prove2.me/theorems/e0491660-0ed7-497e-a4a6-acb8f445c624
-- title:
--   Overshoot double Laplace transform at positive resolvent rate
-- statement:
--   Positive-resolvent part of Exercise 5.5(iii). Use weighted passage potential, the exponential overshoot factor, Tonelli over 0 < x < z, and the potential Laplace transform. The zero-beta zero-discount branch uses almost sure passage when the Laplace exponent at q is positive.
-- source:
--   Kyprianou (2006), Exercise 5.5(iii), positive-resolvent part

import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Set Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.exercise55OvershootDoubleLaplacePositiveV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (alpha beta q : Real) (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (hbq : beta < q)
    (hc : 0 < alpha + Phi q) :
    (∫ x in Ioi (0 : Real), Real.exp (-q*x) *
      exponentialOvershootMoment P Y death alpha beta x ∂volume) =
      (1 - (alpha + Phi beta) / (alpha + Phi q)) / (q-beta) := by sorry
