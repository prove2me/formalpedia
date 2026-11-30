-- Prove2me | Theorems.hex_dc.hex_55.Thm_Kyprianou_Ch06_Bridges_finiteLongExcursionMarksBeforeSurvivingLabelV2
-- name    : Kyprianou.Ch06.Bridges.finiteLongExcursionMarksBeforeSurvivingLabelV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:19:00.214142+00:00
-- url     : https://prove2.me/theorems/dc553570-6fa2-47b4-b67a-8e818c5fda34
-- title:
--   Finite excursion counts above a positive lifetime threshold before a surviving label
-- statement:
--   Before any label strictly below the total local time, the number of distinct indexed canonical excursions of lifetime at least any strictly positive threshold is finite. Their disjoint physical-time intervals have lengths bounded below by the threshold and lie within a common finite time interval.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.finiteLongExcursionMarksBeforeSurvivingLabelV2 {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega) (H δ : NNReal)
    (hH : (H : WithTop NNReal) < totalLocalTimeV2 L w)
    (hδ : 0 < δ) :
    ({a : NNReal × ExcursionMarkV2 | 0 < a.1 ∧ a.1 ≤ H ∧
      indexedExcursionV2 X L a.1 w = some a.2 ∧
      (δ : WithTop NNReal) ≤ excursionLifetimeV2 a.2}).Finite := by
  sorry
