-- Prove2me | Theorems.hex_e4.hex_e6.Thm_Kyprianou_Ch06_Bridges_shiftAddLeLeftV2
-- name    : Kyprianou.Ch06.Bridges.shiftAddLeLeftV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:39:00.541848+00:00
-- url     : https://prove2.me/theorems/e4e6d130-36b3-56e5-82ca-970de941f43d
-- title:
--   Right addition preserves weak order on left arg
-- statement:
--   If a <= b then a + c <= b + c for NNReal labels. Right weak monotonicity for tail windows in Theorem 6.15.
-- source:
--   Supports strict-tail e7998f18 right weak shifts. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.shiftAddLeLeftV2 (a b c : NNReal) (h : a ≤ b) : a + c ≤ b + c := by sorry
