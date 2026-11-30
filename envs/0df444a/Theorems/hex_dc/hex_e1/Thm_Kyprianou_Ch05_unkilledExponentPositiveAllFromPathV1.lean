-- Prove2me | Theorems.hex_dc.hex_e1.Thm_Kyprianou_Ch05_unkilledExponentPositiveAllFromPathV1
-- name    : Kyprianou.Ch05.unkilledExponentPositiveAllFromPathV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:04:05.634395+00:00
-- url     : https://prove2.me/theorems/dce15fc5-7a2b-5c69-a0b5-56dd3545bf14
-- title:
--   A positive Laplace exponent at one forces positive exponent at every positive argument
-- statement:
--   A positive Laplace exponent at one forces positive exponent at every positive argument
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.unkilledExponentPositiveAllFromPathV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (Phi : Real → Real) (hKilled : IsKilledSubordinator P Y death 0)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (d : Real) (Pi : Measure Real) (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (h1 : 0 < Phi 1) : ∀ a : Real, 0 < a → 0 < Phi a := by sorry
