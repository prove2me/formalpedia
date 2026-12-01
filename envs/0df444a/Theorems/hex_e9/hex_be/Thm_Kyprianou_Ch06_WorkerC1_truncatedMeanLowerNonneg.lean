-- Prove2me | Theorems.hex_e9.hex_be.Thm_Kyprianou_Ch06_WorkerC1_truncatedMeanLowerNonneg
-- name    : Kyprianou.Ch06.WorkerC1.truncatedMeanLowerNonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:35:48.581817+00:00
-- url     : https://prove2.me/theorems/e9be9318-7c19-584c-b081-60fc02334338
-- title:
--   Truncated mean lower bound nonnegative
-- statement:
--   For t≥0, 1-exp(-t)≥0, so the truncated potential lower mean is nontrivial.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; lower bound shape for Z_n(t).

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.truncatedMeanLowerNonneg
    (t : Real) (ht : 0 ≤ t) : 0 ≤ 1 - Real.exp (-t) := by sorry
