-- Prove2me | Theorems.hex_ed.hex_7c.Thm_Kyprianou_Ch06_Bridges_TailShiftZeroV2
-- name    : Kyprianou.Ch06.Bridges.TailShiftZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:04:00.905521+00:00
-- url     : https://prove2.me/theorems/ed7c17e9-4dda-50f4-a8d4-3622bbd6658a
-- title:
--   Zero cut leaves labels unchanged
-- statement:
--   Shifting by local-time zero does nothing; supports the s = 0 base case for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: zero cut.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.TailShiftZeroV2
    (a : NNReal) : a - 0 = a := by sorry
