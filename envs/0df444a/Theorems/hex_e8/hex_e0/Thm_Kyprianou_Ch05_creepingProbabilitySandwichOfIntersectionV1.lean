-- Prove2me | Theorems.hex_e8.hex_e0.Thm_Kyprianou_Ch05_creepingProbabilitySandwichOfIntersectionV1
-- name    : Kyprianou.Ch05.creepingProbabilitySandwichOfIntersectionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:57:05.566025+00:00
-- url     : https://prove2.me/theorems/e8e0d607-5974-4f92-83a5-f2e4bb06ae57
-- title:
--   creepingProbabilitySandwichOfIntersectionV1
-- statement:
--   The probability of an event lies between its intersection with a second null-measurable event and that intersection plus the complement probability.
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

theorem Kyprianou.Ch05.creepingProbabilitySandwichOfIntersectionV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (A B : Set Omega) (hB : NullMeasurableSet B P) (a b : ℝ)
    (hBmass : P B = ENNReal.ofReal b)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAB : P (A ∩ B) = ENNReal.ofReal (a*b)) :
    a*b ≤ (P A).toReal ∧ (P A).toReal ≤ a*b+1-b := by sorry
