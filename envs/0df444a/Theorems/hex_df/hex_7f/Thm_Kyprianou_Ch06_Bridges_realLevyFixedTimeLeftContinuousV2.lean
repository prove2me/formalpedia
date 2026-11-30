-- Prove2me | Theorems.hex_df.hex_7f.Thm_Kyprianou_Ch06_Bridges_realLevyFixedTimeLeftContinuousV2
-- name    : Kyprianou.Ch06.Bridges.realLevyFixedTimeLeftContinuousV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:56:30.868125+00:00
-- url     : https://prove2.me/theorems/df7ffb57-f107-556e-9bcd-50790b34bc46
-- title:
--   Chapter 6 Lévy processes have no fixed positive time jumps
-- statement:
--   Zero-time normalisation and the Chapter 3 no-fixed-jump result give continuity from the left at each positive deterministic time.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Topology.Order.LeftRightLim
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The Chapter 6 Lévy interface inherits the deterministic-time no-jump
result from the proved Chapter 3 theorem through zero-time normalisation. -/
theorem Kyprianou.Ch06.Bridges.realLevyFixedTimeLeftContinuousV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (t : NNReal) (ht : 0 < t) :
    ∀ᵐ w ∂P, ContinuousWithinAt (fun s => X s w) (Iio t) t := by
  sorry
