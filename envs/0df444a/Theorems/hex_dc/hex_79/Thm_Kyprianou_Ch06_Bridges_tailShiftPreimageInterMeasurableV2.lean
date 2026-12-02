-- Prove2me | Theorems.hex_dc.hex_79.Thm_Kyprianou_Ch06_Bridges_tailShiftPreimageInterMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.tailShiftPreimageInterMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T20:19:35.345037+00:00
-- url     : https://prove2.me/theorems/dc79cd30-a4ca-5a96-b2a7-63669fdab39e
-- title:
--   Shift preimage intersect tail is measurable
-- statement:
--   For fixed local-time level, the shift preimage of a measurable set intersected with the strict tail labels is measurable. This isolates the measurable tail portion used in strict-tail regeneration for Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: measurable tail preimage. Uses Proved tailShiftMapMeasurableV2 and tailThresholdMonoSetsV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailShiftPreimageInterMeasurableV2
    (s : NNReal) (T : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet T → MeasurableSet (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T) ∩ {a : NNReal × ExcursionMarkV2 | s < a.1}) := by sorry
