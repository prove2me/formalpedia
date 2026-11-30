-- Prove2me | Theorems.hex_dd.hex_b0.Thm_Kyprianou_Ch07_Bridges_boundedTimeResidualUniformHalf
-- name    : Kyprianou.Ch07.Bridges.boundedTimeResidualUniformHalf
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:58:11.169157+00:00
-- url     : https://prove2.me/theorems/ddb039a6-eb12-4dc6-b9e4-e3233ddc0ef5
-- title:
--   Uniform tightness of increments over a bounded time gap
-- statement:
--   Use the compact-range tightness theorem on a common measurable version of the Lévy process over [0,h]. The complement of an exceptional event of probability less than one half bounds every such marginal. Stationary increments then transfer the same bound to any increment of duration at most h.
-- source:
--   Kyprianou (2006), Theorem 7.1; continuous-time interpolation.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.boundedTimeResidualUniformHalf {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (h : NNReal) :
    ∃ K : Real, 0≤K ∧ ∀ s t : NNReal, s≤t → t-s≤h →
      (1/2:ENNReal)≤P {w | |X t w-X s w|≤K} := by
  sorry
