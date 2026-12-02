-- Prove2me | Theorems.hex_f8.hex_7a.Thm_Kyprianou_Ch06_Bridges_shiftTailImageSubsetV2
-- name    : Kyprianou.Ch06.Bridges.shiftTailImageSubsetV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T18:51:51.94636+00:00
-- url     : https://prove2.me/theorems/f87a4569-1aea-5248-b4f0-639de3e402a1
-- title:
--   Shifted strict tail image lies above shifted threshold
-- statement:
--   Shift image of strict tail lies above t-s with measurability. For Theorem 6.15 part 1 tail configurations.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small image step reusing LINKED helpers.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.shiftTailImageSubsetV2
    (s t : NNReal) (hle : s ≤ t) :
    (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ''
      {a : NNReal × ExcursionMarkV2 | t < a.1} ⊆
      {b : NNReal × ExcursionMarkV2 | t - s < b.1}) ∧
      (MeasurableSet {b : NNReal × ExcursionMarkV2 | t - s < b.1} ∧
      Measurable (fun c : NNReal × ExcursionMarkV2 => (c.1 - s, c.2)))) := by sorry
