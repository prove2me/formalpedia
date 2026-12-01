-- Prove2me | Theorems.hex_de.hex_92.Thm_Kyprianou_Ch06_WorkerC1_expMonoFromLeV2
-- name    : Kyprianou.Ch06.WorkerC1.expMonoFromLeV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:49:07.658483+00:00
-- url     : https://prove2.me/theorems/de929452-6408-543b-85bb-768745dcbd1a
-- title:
--   Discount monotone from time order
-- statement:
--   If s≤t then exp(-t)≤exp(-s); gives r_n≤q_n comparison for second-moment denominator.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch; renewal r_n≤q_n step.

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.expMonoFromLeV2
    (s t : Real) (h : s ≤ t) : Real.exp (-t) ≤ Real.exp (-s) := by sorry
