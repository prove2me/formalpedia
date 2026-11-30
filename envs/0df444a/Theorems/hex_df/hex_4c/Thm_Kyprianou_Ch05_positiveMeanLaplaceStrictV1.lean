-- Prove2me | Theorems.hex_df.hex_4c.Thm_Kyprianou_Ch05_positiveMeanLaplaceStrictV1
-- name    : Kyprianou.Ch05.positiveMeanLaplaceStrictV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T00:33:32.955904+00:00
-- url     : https://prove2.me/theorems/df4c50a0-15c0-56ba-b98a-8314a0bbec36
-- title:
--   Positive mean implies strictly subunit Laplace transform
-- statement:
--   Positive mean implies strictly subunit Laplace transform
-- source:
--   Kyprianou (2006), Theorem 5.7; finite-mean passage and creeping reduction.

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.positiveMeanLaplaceStrictV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ w, Y 1 w ∂P) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (-Y 1 w)) ∂P) < 1 := by sorry
