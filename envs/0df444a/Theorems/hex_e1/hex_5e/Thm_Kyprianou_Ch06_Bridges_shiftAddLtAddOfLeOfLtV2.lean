-- Prove2me | Theorems.hex_e1.hex_5e.Thm_Kyprianou_Ch06_Bridges_shiftAddLtAddOfLeOfLtV2
-- name    : Kyprianou.Ch06.Bridges.shiftAddLtAddOfLeOfLtV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:36:07.288625+00:00
-- url     : https://prove2.me/theorems/e15ecac8-1963-59b6-a06e-4a7adf2db33f
-- title:
--   Mixed weak-strict sum is strict
-- statement:
--   If a <= b and c < d then a + c < b + d for NNReal labels. Mixed monotonicity mirror for tail windows in Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18 mixed windows mirror of LtOfLe. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftAddLtAddOfLeOfLtV2 (a b c d : NNReal) (hab : a ≤ b) (hcd : c < d) : a + c < b + d := by sorry
