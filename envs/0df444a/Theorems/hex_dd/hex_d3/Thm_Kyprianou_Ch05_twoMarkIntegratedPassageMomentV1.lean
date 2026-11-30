-- Prove2me | Theorems.hex_dd.hex_d3.Thm_Kyprianou_Ch05_twoMarkIntegratedPassageMomentV1
-- name    : Kyprianou.Ch05.twoMarkIntegratedPassageMomentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:01:20.817989+00:00
-- url     : https://prove2.me/theorems/ddd30dca-c632-4410-a86a-00eb97c1acab
-- title:
--   The spatially integrated jump moment factors into the potential and Levy deficit transforms
-- statement:
--   The spatially integrated jump moment factors into the potential and Levy deficit transforms
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.twoMarkIntegratedPassageMomentV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    [SigmaFinite Pi] [SigmaFinite (U 0)]
    (hU : ∀ᵐ v ∂(U 0), 0 ≤ v) (hPi : ∀ᵐ z ∂Pi, 0 < z)
    (q beta gamma : Real) (hb : 0 ≤ beta) (hg : 0 ≤ gamma) (hq : gamma < q)
    (hfin : ∀ x : Real, 0 < x → ∀ᵐ w ∂P, PassageFinite Y death x w) :
    (∫ x in Ioi (0 : Real), Real.exp (-q*x)*
      jointFirstPassageMoment P Y Yleft death beta gamma x true) =
      ((∫⁻ v, ENNReal.ofReal (Real.exp (-(q+beta)*v)) ∂(U 0)) *
        (∫⁻ z, ENNReal.ofReal ((Real.exp (-gamma*z)-Real.exp (-q*z))/(q-gamma)) ∂Pi)).toReal := by sorry
