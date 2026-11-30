-- Prove2me | Theorems.hex_f3.hex_06.Thm_Kyprianou_Ch05_stablePassageKernelDensityV1
-- name    : Kyprianou.Ch05.stablePassageKernelDensityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T10:10:13.193677+00:00
-- url     : https://prove2.me/theorems/f306175c-8f30-491c-a1e0-0e0fb06ef339
-- title:
--   Evaluate stable passage kernel by change of variables
-- statement:
--   Evaluate stable passage kernel by change of variables
-- source:
--   Kyprianou (2006), Exercise 5.6(iii), pp. 135–136, 325–326

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05

theorem Kyprianou.Ch05.stablePassageKernelDensityV1 (alpha x : Real) (ha : 0 < alpha) (hb : alpha < 1) (hx : 0 < x) (A B : Set Real) (hA : MeasurableSet A) (hB : MeasurableSet B) (hAs : A ⊆ Set.Ioi 0) (hBs : B ⊆ Set.Ioc 0 x) : jumpPotentialKernel (((volume : Measure Real).restrict (Set.Ioi 0)).withDensity (fun z : Real => ENNReal.ofReal (z ^ (alpha-1) / Real.Gamma alpha))) (((volume : Measure Real).restrict (Set.Ioi 0)).withDensity (fun z : Real => ENNReal.ofReal (z ^ (-1-alpha) / (-Real.Gamma (-alpha))))) x A B = ∫⁻ u in A, (∫⁻ y in B, ENNReal.ofReal ((alpha * Real.sin (Real.pi*alpha) / Real.pi) * (x-y) ^ (alpha-1) * (y+u) ^ (-1-alpha)) ∂volume) ∂volume := by sorry
