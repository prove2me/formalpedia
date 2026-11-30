-- Prove2me | Theorems.hex_de.hex_50.Thm_Kyprianou_Ch05_unkilledPassageAEFromPositiveLaplaceV1
-- name    : Kyprianou.Ch05.unkilledPassageAEFromPositiveLaplaceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:56:56.732794+00:00
-- url     : https://prove2.me/theorems/de50e880-686d-54cc-8ba6-6cba059e258d
-- title:
--   Positive Laplace exponent forces finite passage almost surely
-- statement:
--   Positive Laplace exponent forces finite passage almost surely
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05

theorem Kyprianou.Ch05.unkilledPassageAEFromPositiveLaplaceV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (Phi : Real → Real) (hKilled : IsKilledSubordinator P Y death 0)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hPhi : 0 < Phi 1) (x : Real) :
    ∀ᵐ w ∂P, PassageFinite Y death x w := by sorry
