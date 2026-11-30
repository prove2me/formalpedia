-- Prove2me | Theorems.hex_dd.hex_dd.Thm_Kyprianou_Ch05_positiveDilationDoubleSetLIntegralV1
-- name    : Kyprianou.Ch05.positiveDilationDoubleSetLIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:23:37.551467+00:00
-- url     : https://prove2.me/theorems/dddd179d-1848-5d0f-bd55-18ff55870bb0
-- title:
--   Two-dimensional nonnegative rectangle dilation
-- statement:
--   Two-dimensional nonnegative rectangle dilation
-- source:
--   Kyprianou (2006), Exercise 5.6

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveDilationDoubleSetLIntegralV1 (x : Real) (hx : 0 < x) (k : Real × Real → ENNReal) (hk : Measurable k)
    (A B : Set Real) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ u in (fun u : Real => u/x) ⁻¹' A,
      ∫⁻ y in (fun y : Real => y/x) ⁻¹' B, k (u,y)) =
      ∫⁻ u in A, ∫⁻ y in B, ENNReal.ofReal (x^2) * k (x*u,x*y) := by sorry
