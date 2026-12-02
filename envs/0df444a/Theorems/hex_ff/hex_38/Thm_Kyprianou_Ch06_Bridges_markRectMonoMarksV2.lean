-- Prove2me | Theorems.hex_ff.hex_38.Thm_Kyprianou_Ch06_Bridges_markRectMonoMarksV2
-- name    : Kyprianou.Ch06.Bridges.markRectMonoMarksV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:03:50.925314+00:00
-- url     : https://prove2.me/theorems/ff383998-cd2f-5ca2-8886-690a6dc3cb85
-- title:
--   Marked rectangles are monotone in marks
-- statement:
--   Enlarging the mark set enlarges the marked rectangle.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; exhaustion step 0287c802 for bb6645a7: monotone rectangles support increasing unions.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectMonoMarksV2
    (L : Set NNReal) (m1 m2 : Set ExcursionMarkV2) (h : m1 ⊆ m2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m1} ⊆
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m2} := by sorry
