-- Prove2me | Theorems.hex_f1.hex_d2.Thm_Kyprianou_Ch06_Bridges_unionPriorTailMarksV2
-- name    : Kyprianou.Ch06.Bridges.unionPriorTailMarksV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:30:11.288105+00:00
-- url     : https://prove2.me/theorems/f1d2d061-72ba-5c43-8804-ba678d127c5d
-- title:
--   Prior and tail mark sets cover all marks
-- statement:
--   Every excursion mark is either at or below s or strictly above s.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18. Mark-typed analogue of unionPriorTailLabelsV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.unionPriorTailMarksV2
    (s : NNReal) :
    {a : NNReal × ExcursionMarkV2 | a.1 <= s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ := by sorry
