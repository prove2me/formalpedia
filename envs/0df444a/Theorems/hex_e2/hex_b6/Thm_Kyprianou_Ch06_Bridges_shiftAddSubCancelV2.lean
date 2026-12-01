-- Prove2me | Theorems.hex_e2.hex_b6.Thm_Kyprianou_Ch06_Bridges_shiftAddSubCancelV2
-- name    : Kyprianou.Ch06.Bridges.shiftAddSubCancelV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:46:19.487053+00:00
-- url     : https://prove2.me/theorems/e2b6fc7b-13c4-526d-b03c-199b5c8b907c
-- title:
--   Shift addition cancels truncated subtraction
-- statement:
--   Adding back a truncated difference recovers the original NNReal under the order hypothesis.
-- source:
--   Supports tail shift invertibility for Theorem 6.15 prior/tail decomposition.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.shiftAddSubCancelV2
    (s a : NNReal) (h : s ≤ a) :
    s + (a - s) = a := by sorry
