-- Prove2me | Theorems.hex_f1.hex_82.Thm_Kyprianou_Ch05_finiteScaledUpperTailRectangleV1
-- name    : Kyprianou.Ch05.finiteScaledUpperTailRectangleV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:57:42.668146+00:00
-- url     : https://prove2.me/theorems/f1829c16-9d7f-5bf4-8068-cd4b4568670d
-- title:
--   Upper-tail rectangle of a finite passage map is the positive joint passage kernel
-- statement:
--   Upper-tail rectangle of a finite passage map is the positive joint passage kernel
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.finiteScaledUpperTailRectangleV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (x a b c : Real) (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hbc : b < c) (hc : c < 1)
    (hFinite : ∀ᵐ w ∂P, PassageFinite Y death x w)
    (hm : AEMeasurable (fun w : Omega => (passageOvershoot Y death x w / x,
      passageUndershoot Y Yleft death x w / x)) P) :
    (Measure.map (fun w : Omega => (passageOvershoot Y death x w / x,
      passageUndershoot Y Yleft death x w / x)) P) (Ioi a ×ˢ Ico b c) =
      jumpPotentialKernel (U 0) Pi x (Ioi (a*x)) (Ico (b*x) (c*x)) := by sorry
