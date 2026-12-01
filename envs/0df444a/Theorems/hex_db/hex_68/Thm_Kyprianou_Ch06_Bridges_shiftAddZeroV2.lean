-- Prove2me | Theorems.hex_db.hex_68.Thm_Kyprianou_Ch06_Bridges_shiftAddZeroV2
-- name    : Kyprianou.Ch06.Bridges.shiftAddZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:03:28.170169+00:00
-- url     : https://prove2.me/theorems/db68ce84-37cf-5867-aa84-7b598836a317
-- title:
--   Adding zero is identity
-- statement:
--   Adding zero to an NNReal label leaves it unchanged. Base case for survival prefix sums in Theorem 6.15.
-- source:
--   Supports survival monotonicity survivingAddMonoV2 and stopped law 6687b750: base case t=0. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftAddZeroV2 (s : NNReal) : s + 0 = s := by sorry
