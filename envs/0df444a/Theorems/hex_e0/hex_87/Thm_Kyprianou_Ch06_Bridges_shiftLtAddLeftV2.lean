-- Prove2me | Theorems.hex_e0.hex_87.Thm_Kyprianou_Ch06_Bridges_shiftLtAddLeftV2
-- name    : Kyprianou.Ch06.Bridges.shiftLtAddLeftV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:36:07.233318+00:00
-- url     : https://prove2.me/theorems/e08704c5-697b-5391-8c18-b8c3560e3190
-- title:
--   Left addition preserves strict order
-- statement:
--   If a < b then c + a < c + b for NNReal labels. Left strict monotonicity for tail shifts in Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18 left shifts mirror of LtAddRight. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftLtAddLeftV2 (a b c : NNReal) (h : a < b) : c + a < c + b := by sorry
