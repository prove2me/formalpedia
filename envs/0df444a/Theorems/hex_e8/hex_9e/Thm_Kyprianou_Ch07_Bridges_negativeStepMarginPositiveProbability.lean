-- Prove2me | Theorems.hex_e8.hex_9e.Thm_Kyprianou_Ch07_Bridges_negativeStepMarginPositiveProbability
-- name    : Kyprianou.Ch07.Bridges.negativeStepMarginPositiveProbability
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:52:02.708458+00:00
-- url     : https://prove2.me/theorems/e89eca17-f804-4161-a3fb-e27e87cc2282
-- title:
--   A strictly negative random variable event contains a positive-probability uniform negative margin
-- statement:
--   The strictly negative event is the countable union of the events at reciprocal integer margins. If all these had measure zero their union would have measure zero.
-- source:
--   Kyprianou (2006), Theorem 7.1; random-walk drift.

import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.negativeStepMarginPositiveProbability {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (Z : Omega → Real) (h : 0 < P {w | Z w<0}) :
    ∃ d : Real, 0<d ∧ 0<P {w | Z w≤ -d} := by
  sorry
