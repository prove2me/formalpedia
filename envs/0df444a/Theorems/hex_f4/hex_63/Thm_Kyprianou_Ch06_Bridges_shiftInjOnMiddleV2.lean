-- Prove2me | Theorems.hex_f4.hex_63.Thm_Kyprianou_Ch06_Bridges_shiftInjOnMiddleV2
-- name    : Kyprianou.Ch06.Bridges.shiftInjOnMiddleV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T18:40:14.444267+00:00
-- url     : https://prove2.me/theorems/f46364a1-804b-527b-9cbf-bef1485e4d74
-- title:
--   Shift is injective on middle slice
-- statement:
--   Shift map is injective on the middle slice, with slice measurability and shift measurability. For ordered countable tail configurations in Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small injectivity step reusing LINKED helpers.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.shiftInjOnMiddleV2
    (s t : NNReal) (hle : s ≤ t) :
    (∀ a b : NNReal × ExcursionMarkV2, s < a.1 → a.1 ≤ t →
      s < b.1 → b.1 ≤ t →
      (a.1 - s, a.2) = (b.1 - s, b.2) → a = b) ∧
      (MeasurableSet {a : NNReal × ExcursionMarkV2 | s < a.1 ∧ a.1 ≤ t} ∧
      Measurable (fun c : NNReal × ExcursionMarkV2 => (c.1 - s, c.2))) := by sorry
