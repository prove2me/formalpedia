-- Prove2me | Theorems.hex_f4.hex_9a.Thm_Kyprianou_Ch05_unkilledPositiveJointTailMapV1
-- name    : Kyprianou.Ch05.unkilledPositiveJointTailMapV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:59:12.703578+00:00
-- url     : https://prove2.me/theorems/f49aded1-b6bf-40a0-a461-318a8c21c3e8
-- title:
--   Unkilled positive joint-tail map identity
-- statement:
--   Identify the upper-right tail of the unscaled passage pair law with the jump potential kernel, using the almost-sure passage boundary.
-- source:
--   Kyprianou (2006), Theorems 5.6 and 5.7

import Mathlib.MeasureTheory.Measure.Map
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.unkilledPositiveJointTailMapV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (x a b : Real) (hx : 0 < x) (ha : 0 < a) (hb : 0 ≤ b)
    (hFinite : ∀ᵐ w ∂P, PassageFinite Y death x w)
    (hm : AEMeasurable (fun w : Omega => (passageOvershoot Y death x w,
      passageUndershoot Y Yleft death x w)) P) :
    (Measure.map (fun w : Omega => (passageOvershoot Y death x w,
      passageUndershoot Y Yleft death x w)) P) (Ioi a ×ˢ Ioi b) =
      jumpPotentialKernel (U 0) Pi x (Ioi a) (Ioi b ∩ Icc 0 x) := by sorry
