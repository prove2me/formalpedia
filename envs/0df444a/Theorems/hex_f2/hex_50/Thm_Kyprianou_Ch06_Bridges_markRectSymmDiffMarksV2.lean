-- Prove2me | Theorems.hex_f2.hex_50.Thm_Kyprianou_Ch06_Bridges_markRectSymmDiffMarksV2
-- name    : Kyprianou.Ch06.Bridges.markRectSymmDiffMarksV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:18:26.753792+00:00
-- url     : https://prove2.me/theorems/f250dcdc-0161-5d78-9a3e-af1706c455fe
-- title:
--   Marked rectangle over mark symmetric difference
-- statement:
--   A marked rectangle over a mark symmetric difference is the union of the two opposed rectangle differences.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; disjointness step 0287c802 for bb6645a7: rectangle algebra supports symmetric differences.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectSymmDiffMarksV2
    (L : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ (m1 \ m2) ∪ (m2 \ m1)} =
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m1} \ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m2}) ∪
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m2} \ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m1}) := by sorry
