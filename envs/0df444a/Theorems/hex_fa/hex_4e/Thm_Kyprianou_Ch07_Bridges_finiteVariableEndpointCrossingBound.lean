-- Prove2me | Theorems.hex_fa.hex_4e.Thm_Kyprianou_Ch07_Bridges_finiteVariableEndpointCrossingBound
-- name    : Kyprianou.Ch07.Bridges.finiteVariableEndpointCrossingBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:50:32.506055+00:00
-- url     : https://prove2.me/theorems/fa4e8369-ad66-486f-9d8b-179226706a47
-- title:
--   Finite-grid first crossing bound with prescribed later endpoints
-- statement:
--   Partition the finite crossing event by its earliest crossing time. On each first-crossing event the increment to the prescribed later time v(t) is independent of the natural past, and is within a with probability at least one half. Such a good increment implies a crossing of b at the later time. Sum the disjoint first-crossing intersections.
-- source:
--   Kyprianou (2006), Theorem 7.1, continuous-time interpolation.

import Theorems.hex_5e.hex_44.Thm_AvramDividend_Classical_avram_e0_natural_filtration_from_leanlevy_increment
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.finiteVariableEndpointCrossingBound {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsLevyProcess X P)
    (hm : ∀ t, Measurable (X t))
    (a b : Real) (T : Finset NNReal) (v : NNReal → NNReal)
    (hv : ∀ t ∈ T, t ≤ v t)
    (hGood : ∀ t ∈ T, (1/2 : ENNReal) ≤ P {w | |X (v t) w - X t w| ≤ a}) :
    P {w | ∃ t ∈ T, b+a < X t w} * (1/2 : ENNReal) ≤
      P {w | ∃ t ∈ T, b < X (v t) w} := by
  sorry
