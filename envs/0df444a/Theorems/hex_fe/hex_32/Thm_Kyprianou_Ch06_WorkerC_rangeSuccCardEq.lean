-- Prove2me | Theorems.hex_fe.hex_32.Thm_Kyprianou_Ch06_WorkerC_rangeSuccCardEq
-- name    : Kyprianou.Ch06.WorkerC.rangeSuccCardEq
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:35:54.106457+00:00
-- url     : https://prove2.me/theorems/fe324400-2ee7-5033-a338-4cc267b83fbe
-- title:
--   Range successor cardinality
-- statement:
--   Card of range(n+1) is n+1; supports ncard correspondence for contact count N_t and marked sum over range(N_t+1).
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; contact-count cardinality.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.rangeSuccCardEq
    (n : Nat) : (Finset.range (n + 1)).card = n + 1 := by sorry
