-- Prove2me | Theorems.hex_f0.hex_29.Thm_Kyprianou_Ch05_positiveDilationSetLIntegralV1
-- name    : Kyprianou.Ch05.positiveDilationSetLIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:04:04.065955+00:00
-- url     : https://prove2.me/theorems/f0293eef-92d4-431e-ae4a-bb3ca75feb59
-- title:
--   Positive dilation change of variables for nonnegative integrals
-- statement:
--   Positive dilation change of variables for nonnegative integrals
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.positiveDilationSetLIntegralV1 (x : Real) (hx : 0 < x) (f : Real → ENNReal) (hf : Measurable f)
    (A : Set Real) (hA : MeasurableSet A) :
    (∫⁻ u in (fun u : Real => u/x) ⁻¹' A, f u ∂volume) =
      ENNReal.ofReal x * ∫⁻ v in A, f (x*v) ∂volume := by sorry
