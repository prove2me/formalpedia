-- Prove2me | Theorems.hex_e4.hex_36.Thm_Kyprianou_Ch05_fullWeightedPassageSpatialIntegrableV1
-- name    : Kyprianou.Ch05.fullWeightedPassageSpatialIntegrableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:34:16.636795+00:00
-- url     : https://prove2.me/theorems/e43616c8-6e13-42e7-b625-8f0e3f42d4c9
-- title:
--   Integrability of weighted full passage moments
-- statement:
--   The exponential spatial weight makes the full passage moment integrable.
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.fullWeightedPassageSpatialIntegrableV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (h1 : 0 < Phi 1) (q beta gamma : Real) (hq : 0 < q) (hb : 0 ≤ beta) (hg : 0 ≤ gamma) :
    IntegrableOn (fun x => Real.exp (-q*x)*jointFirstPassageMoment P Y Yleft death beta gamma x false) (Ioi 0) := by sorry
