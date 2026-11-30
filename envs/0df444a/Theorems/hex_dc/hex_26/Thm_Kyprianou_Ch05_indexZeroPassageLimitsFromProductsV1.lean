-- Prove2me | Theorems.hex_dc.hex_26.Thm_Kyprianou_Ch05_indexZeroPassageLimitsFromProductsV1
-- name    : Kyprianou.Ch05.indexZeroPassageLimitsFromProductsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:48:04.916744+00:00
-- url     : https://prove2.me/theorems/dc26f3cb-fce9-5da7-9b82-49de1707d866
-- title:
--   Index zero passage limits from the potential-tail product limits
-- statement:
--   Index zero passage limits from the potential-tail product limits
-- source:
--   Kyprianou (2006), Exercise 5.7

import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05

open Set

theorem Kyprianou.Ch05.indexZeroPassageLimitsFromProductsV1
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
    (l : Filter Real) (hp : ∀ᶠ x in l, 0 < x)
    (hprod : ∀ a m : Real, 0 < a → 0 < m →
      Tendsto (fun x : Real => ((U 0) (Set.Icc 0 (a*x))).toReal *
        (Pi (Set.Ioi ((1+m)*x))).toReal) l (nhds 1)) :
    (∀ epsilon : Real, 0 < epsilon →
      Tendsto (fun x : Real => (P {w : Omega | PassageFinite Y death x w ∧
        Yleft (passageFiniteTime Y death x w) w / x > epsilon}).toReal) l (nhds 0)) ∧
    (∀ M : Real, 0 < M →
      Tendsto (fun x : Real => (P {w : Omega | PassageFinite Y death x w ∧
        passageOvershoot Y death x w / x ≤ M}).toReal) l (nhds 0)) := by sorry
