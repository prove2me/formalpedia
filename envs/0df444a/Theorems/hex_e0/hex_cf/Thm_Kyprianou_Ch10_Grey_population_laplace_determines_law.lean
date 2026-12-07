-- Prove2me | Theorems.hex_e0.hex_cf.Thm_Kyprianou_Ch10_Grey_population_laplace_determines_law
-- name    : Kyprianou.Ch10.Grey.population_laplace_determines_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T23:08:05.928674+00:00
-- url     : https://prove2.me/theorems/e0cffab7-e71e-5354-99f9-438afbc326a5
-- title:
--   Positive integer Laplace transforms determine an extended population law
-- statement:
--   The unit exponential is a continuous injection on extended nonnegative mass. Its positive powers are the integer Laplace kernels, and the zeroth moment is fixed by total probability. This allows an atom at infinity.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open MeasureTheory Kyprianou.Ch10
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Grey.population_laplace_determines_law (P Q : ProbabilityMeasure Mass)
    (h : ∀ n : ℕ, n ≠ 0 →
      (∫⁻ z, expNegMass (n : Time) z ∂(P : Measure Mass)) =
        ∫⁻ z, expNegMass (n : Time) z ∂(Q : Measure Mass)) : P = Q := by sorry
