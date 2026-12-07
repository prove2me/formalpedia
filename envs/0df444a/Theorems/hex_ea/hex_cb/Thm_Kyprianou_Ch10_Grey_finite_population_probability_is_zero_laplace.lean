-- Prove2me | Theorems.hex_ea.hex_cb.Thm_Kyprianou_Ch10_Grey_finite_population_probability_is_zero_laplace
-- name    : Kyprianou.Ch10.Grey.finite_population_probability_is_zero_laplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:24:51.985488+00:00
-- url     : https://prove2.me/theorems/eacb8581-836a-5a4c-90c0-21fe16a6bcab
-- title:
--   The zero-parameter population Laplace transform is the finite-mass probability
-- statement:
--   The extended zero-parameter kernel is one at finite mass and zero at infinity.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.finite_population_probability_is_zero_laplace {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (t x : Time) :
    laplace Y x t 0 = Y.law x {w | Y.process t w ≠ ⊤} := by
  sorry
