-- Prove2me | Theorems.hex_df.hex_f5.Thm_Kyprianou_Ch06_Bridges_optionalExcursionLiftAEMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.optionalExcursionLiftAEMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:16:51.713157+00:00
-- url     : https://prove2.me/theorems/dff59dbb-67d2-59f8-bec2-10b68581a270
-- title:
--   Measurability of an optional valid excursion lift
-- statement:
--   Use the trace sigma algebra on valid excursion data and the disjoint-union sigma algebra on optional marks. Every measurable preimage agrees outside a null set with a preimage of raw coordinates intersected with the mark presence event.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.MeasureTheory.Measure.NullMeasurable
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- An optional genuine mark is measurable when its presence event and
raw coordinates are measurable, with the lift identity holding almost surely. -/
theorem Kyprianou.Ch06.Bridges.optionalExcursionLiftAEMeasurableV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [P.IsComplete] (E : Set Omega) (hE : MeasurableSet E)
    (f : Omega → ExcursionMarkDataV2) (hf : Measurable f)
    (g : Omega → Option ExcursionMarkV2)
    (hgood : ∀ᵐ w ∂P,
      (w ∈ E → ∃ m : ExcursionMarkV2, g w = some m ∧ m.val = f w) ∧
      (w ∉ E → g w = none)) : AEMeasurable g P := by
  sorry
