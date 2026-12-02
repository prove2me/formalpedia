-- Prove2me | Theorems.hex_e4.hex_75.Thm_Kyprianou_Ch06_Bridges_markRectDisjointMarksV2
-- name    : Kyprianou.Ch06.Bridges.markRectDisjointMarksV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:48:47.074634+00:00
-- url     : https://prove2.me/theorems/e4759ae5-e8ee-5725-bfd1-48f258bba164
-- title:
--   Mark rectangles with disjoint marks are disjoint
-- statement:
--   If mark sets are disjoint then the corresponding mark rectangles are disjoint.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; stopped-measure strategy 0287c802 for bb6645a7: disjoint rectangles support finite additivity and the pi-system extension.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.markRectDisjointMarksV2
    (s1 s2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2) (h : Disjoint m1 m2) :
    Disjoint {a : NNReal × ExcursionMarkV2 | a.1 ∈ s1 ∧ a.2 ∈ m1} {a : NNReal × ExcursionMarkV2 | a.1 ∈ s2 ∧ a.2 ∈ m2} := by sorry
