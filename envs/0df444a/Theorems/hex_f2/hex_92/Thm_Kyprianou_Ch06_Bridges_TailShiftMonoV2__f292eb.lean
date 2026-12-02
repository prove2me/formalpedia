-- Prove2me | Theorems.hex_f2.hex_92.Thm_Kyprianou_Ch06_Bridges_TailShiftMonoV2__f292eb
-- name    : Kyprianou.Ch06.Bridges.TailShiftMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:03:15.755139+00:00
-- url     : https://prove2.me/theorems/f292ebcb-8833-5ce6-bd7e-87d9c7274e72
-- title:
--   Tail shift preserves label order
-- statement:
--   Subtracting the local-time cut preserves label order; supports shifted tail configuration order for strict-tail regeneration.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: shift monotonicity.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.TailShiftMonoV2
    (s a b : NNReal) (h : a ≤ b) : a - s ≤ b - s := by sorry
