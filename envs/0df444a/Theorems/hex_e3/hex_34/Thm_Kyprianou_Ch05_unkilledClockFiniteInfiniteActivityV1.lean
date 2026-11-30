-- Prove2me | Theorems.hex_e3.hex_34.Thm_Kyprianou_Ch05_unkilledClockFiniteInfiniteActivityV1
-- name    : Kyprianou.Ch05.unkilledClockFiniteInfiniteActivityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:09:42.588599+00:00
-- url     : https://prove2.me/theorems/e3344006-94f9-48c7-8f72-96e57aa1b75e
-- title:
--   unkilledClockFiniteInfiniteActivityV1
-- statement:
--   Remove killing using a constant infinite death clock and subtract the killing rate from the Laplace exponent. The verified zero-killing finite-passage result gives finite underlying passage clocks.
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

theorem Kyprianou.Ch05.unkilledClockFiniteInfiniteActivityV1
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
    (x : ℝ) (hx : 0 < x)
    (T : ℝ × (NNReal → ℝ) → ENNReal)
    (hT : ∀ (x : ℝ) (f : NNReal → ℝ), 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) '' {t : NNReal | 0 < t ∧ x < f t})) :
    ∀ᵐ w ∂P, T (x,fun t => Y t w) ≠ ⊤ := by sorry
