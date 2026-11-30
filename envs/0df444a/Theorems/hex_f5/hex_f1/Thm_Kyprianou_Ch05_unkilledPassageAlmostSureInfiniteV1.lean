-- Prove2me | Theorems.hex_f5.hex_f1.Thm_Kyprianou_Ch05_unkilledPassageAlmostSureInfiniteV1
-- name    : Kyprianou.Ch05.unkilledPassageAlmostSureInfiniteV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:49:21.34207+00:00
-- url     : https://prove2.me/theorems/f5f18385-5604-549f-b730-e277d963e337
-- title:
--   unkilledPassageAlmostSureInfiniteV1
-- statement:
--   For zero killing and infinite activity the unit-time Laplace transform is strictly below one. The geometric passage bound then implies almost-sure finite passage without any moment assumption.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.unkilledPassageAlmostSureInfiniteV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (hInfinite : Pi (Ioi (0 : ℝ)) = ⊤)
    (U : ℝ → Measure ℝ) (hPotential : IsKilledPotentialFamily P Y death U)
    (heta : eta = 0) (x : ℝ) :
    ∀ᵐ w ∂P, PassageFinite Y death x w := by sorry
