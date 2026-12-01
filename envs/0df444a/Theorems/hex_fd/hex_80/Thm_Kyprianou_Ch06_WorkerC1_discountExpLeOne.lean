-- Prove2me | Theorems.hex_fd.hex_80.Thm_Kyprianou_Ch06_WorkerC1_discountExpLeOne
-- name    : Kyprianou.Ch06.WorkerC1.discountExpLeOne
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:32:15.68577+00:00
-- url     : https://prove2.me/theorems/fd803667-d21e-5365-91f5-fa07596c940a
-- title:
--   Discount factor bounded by one
-- statement:
--   For nonnegative discount d, exp(-d)≤1. Isolates D_{n,i}≤1 step for truncated potential comparison.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; discount bound for contact-mesh potential.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.discountExpLeOne
    (d : Real) (hd : 0 ≤ d) : Real.exp (-d) ≤ 1 := by sorry
