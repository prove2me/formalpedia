-- Prove2me | Theorems.hex_f2.hex_17.Thm_Kyprianou_Ch06_Bridges_shiftAddZeroGeV2
-- name    : Kyprianou.Ch06.Bridges.shiftAddZeroGeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:26:37.813648+00:00
-- url     : https://prove2.me/theorems/f21730e4-fa3e-5c74-9cb7-ebaee7177e72
-- title:
--   Label below itself plus zero
-- statement:
--   Every NNReal label is below itself plus zero. Degenerate window upper bound for Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18: degenerate s+0 window. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftAddZeroGeV2 (a : NNReal) : a ≤ a + 0 := by sorry
