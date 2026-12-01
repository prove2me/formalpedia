-- Prove2me | Theorems.hex_e6.hex_3d.Thm_Kyprianou_Ch06_Bridges_shiftAddLtAddOfLtOfLeV2
-- name    : Kyprianou.Ch06.Bridges.shiftAddLtAddOfLtOfLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:32:38.571159+00:00
-- url     : https://prove2.me/theorems/e63d918e-ae73-5e3d-a7af-a77567256039
-- title:
--   Mixed strict-weak sum is strict
-- statement:
--   If a < b and c <= d then a + c < b + d for NNReal labels. Mixed monotonicity for tail windows in Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18 mixed windows. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftAddLtAddOfLtOfLeV2 (a b c d : NNReal) (hab : a < b) (hcd : c ≤ d) : a + c < b + d := by sorry
