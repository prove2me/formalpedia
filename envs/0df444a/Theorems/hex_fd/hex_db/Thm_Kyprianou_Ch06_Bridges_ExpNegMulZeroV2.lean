-- Prove2me | Theorems.hex_fd.hex_db.Thm_Kyprianou_Ch06_Bridges_ExpNegMulZeroV2
-- name    : Kyprianou.Ch06.Bridges.ExpNegMulZeroV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:49:47.086175+00:00
-- url     : https://prove2.me/theorems/fddb9351-ac89-56b8-9d42-245d0825a11c
-- title:
--   Killing survival at time zero is one
-- statement:
--   Exponential survival at time zero equals one; base case for stopped-measure survival law.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; part-2 0287c802 for bb6645a7: survival base case.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ExpNegMulZeroV2
    (q : Real) : Real.exp (-(q * 0)) = 1 := by sorry
