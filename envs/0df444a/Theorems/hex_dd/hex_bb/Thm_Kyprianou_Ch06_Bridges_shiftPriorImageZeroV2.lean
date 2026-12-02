-- Prove2me | Theorems.hex_dd.hex_bb.Thm_Kyprianou_Ch06_Bridges_shiftPriorImageZeroV2
-- name    : Kyprianou.Ch06.Bridges.shiftPriorImageZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T19:00:22.659357+00:00
-- url     : https://prove2.me/theorems/ddbbbc33-83e0-50eb-be61-706305be5c8f
-- title:
--   Prior shift image lies at zero
-- statement:
--   Prior shift image collapses to zero first coordinate with measurability. For Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small image step reusing LINKED helpers.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.shiftPriorImageZeroV2
    (s t : NNReal) (hle : s ≤ t) :
    (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ''
      {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ⊆
      {b : NNReal × ExcursionMarkV2 | b.1 = 0}) ∧
      (MeasurableSet {b : NNReal × ExcursionMarkV2 | b.1 = 0} ∧
      Measurable (fun c : NNReal × ExcursionMarkV2 => (c.1 - s, c.2)))) := by sorry
