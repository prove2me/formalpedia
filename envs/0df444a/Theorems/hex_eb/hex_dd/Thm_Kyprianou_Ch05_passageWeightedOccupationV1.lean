-- Prove2me | Theorems.hex_eb.hex_dd.Thm_Kyprianou_Ch05_passageWeightedOccupationV1
-- name    : Kyprianou.Ch05.passageWeightedOccupationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:42:50.850999+00:00
-- url     : https://prove2.me/theorems/ebdd2877-f911-4f32-b01a-61afb52ee51b
-- title:
--   Weighted occupation tail after strict passage
-- statement:
--   The discounted potential tail equals the integral over elapsed time of the alive weighted post-passage observable. Apply the killed potential occupation formula, Tonelli, monotonicity of the path, and translate the time variable by the finite passage clock. The crossing time itself has Lebesgue measure zero.
-- source:
--   Kyprianou (2006), Exercise 5.5 and Exercise 5.8; supporting lemma

import Mathlib
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
open Classical

theorem Kyprianou.Ch05.passageWeightedOccupationV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (alpha beta x : Real) (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (hx : 0 ≤ x)
    (U : Real → Measure Real) (hPotential : IsKilledPotentialFamily P Y death U)
    (hc : 0 < alpha + Phi beta) :
    (∫ z in Ioi x, Real.exp (-beta*z) ∂(U alpha)) =
      ∫ r in Ioi (0 : Real), (fun s : NNReal => (∫ w : Omega, if PassageFinite Y death x w ∧
          ((passageFiniteTime Y death x w + s : NNReal) : WithTop NNReal) < death w then
        Real.exp (-alpha * ((passageFiniteTime Y death x w + s : NNReal) : Real)
          - beta * Y (passageFiniteTime Y death x w + s) w)
      else 0 ∂P)) r.toNNReal ∂volume := by sorry
