-- Prove2me | Theorems.hex_e8.hex_51.Thm_Kyprianou_Ch06_WorkerC_natCastNonnegV2
-- name    : Kyprianou.Ch06.WorkerC.natCastNonnegV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:01:25.345937+00:00
-- url     : https://prove2.me/theorems/e851ac67-9d02-555d-84a6-0561293a38e2
-- title:
--   Natural cast nonnegativity
-- statement:
--   Natural casts are nonnegative; supports contact-count and marked-sum indexing.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; count indexing.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.natCastNonnegV2
    (n : Nat) : 0 ≤ (n : Real) := by sorry
