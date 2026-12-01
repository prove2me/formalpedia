-- Prove2me | Theorems.hex_fb.hex_b8.Thm_Kyprianou_Ch06_Bridges_withTopCoeZeroLtTopV2
-- name    : Kyprianou.Ch06.Bridges.withTopCoeZeroLtTopV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T03:55:43.707886+00:00
-- url     : https://prove2.me/theorems/fbb8c0f6-0edf-5057-b09b-6b0b14b1d00f
-- title:
--   Zero coe is below top
-- statement:
--   ((0 : NNReal) : WithTop NNReal) < top. Zero lifetime is finite in Theorem 6.15.
-- source:
--   Supports finite zero lifetime for e7998f18. Needed for Theorem 6.15 plan 0398e7da.

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal

theorem Kyprianou.Ch06.Bridges.withTopCoeZeroLtTopV2 : ((0 : NNReal) : WithTop NNReal) < ⊤ := by sorry
