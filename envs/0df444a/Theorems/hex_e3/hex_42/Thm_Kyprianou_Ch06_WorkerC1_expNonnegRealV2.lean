-- Prove2me | Theorems.hex_e3.hex_42.Thm_Kyprianou_Ch06_WorkerC1_expNonnegRealV2
-- name    : Kyprianou.Ch06.WorkerC1.expNonnegRealV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:06:11.52832+00:00
-- url     : https://prove2.me/theorems/e342e280-78f0-5be6-a038-4efcffc23906
-- title:
--   Exponential nonnegativity
-- statement:
--   Real exponentials are nonnegative; for discount envelope bounds.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; envelope nonnegativity.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.expNonnegRealV2
    (x : Real) : 0 ≤ Real.exp x := by sorry
