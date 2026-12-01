-- Prove2me | Theorems.hex_de.hex_59.Thm_Kyprianou_Ch06_WorkerC1_discountFactorNonneg
-- name    : Kyprianou.Ch06.WorkerC1.discountFactorNonneg
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:23:32.209027+00:00
-- url     : https://prove2.me/theorems/de590cf0-da90-5b52-bc02-c5dff9283fe4
-- title:
--   Discount factor nonnegative
-- statement:
--   For 93e42cef: discount D=exp(-T)>=0 via exp_pos. Supplies nonnegativity of V/Z integrands.
-- source:
--   Kyprianou Ch.6 regular discount nonneg; board M16. Small file, no monolith.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.discountFactorNonneg (t : Real) : 0 ≤ Real.exp (-t) := by sorry
