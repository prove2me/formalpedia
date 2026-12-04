-- Prove2me | Theorems.hex_fc.hex_d4.Thm_arbitraryLIntegralPreservedByCompletionV1
-- name    : arbitraryLIntegralPreservedByCompletionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:10:34.29479+00:00
-- url     : https://prove2.me/theorems/fcd4b5b7-2c7d-5d07-840f-6a8879b29d55
-- title:
--   Completion preserves every nonnegative Lebesgue integral
-- statement:
--   The nonnegative Lebesgue integral of an arbitrary function, with no measurability assumption, is unchanged by completing the measure.
-- source:
--   Kyprianou Chapter 7, Theorem 7.7, probability-space completion

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem arbitraryLIntegralPreservedByCompletionV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) (f : Omega → ENNReal) :
    (∫⁻ w : NullMeasurableSpace Omega P, f w ∂P.completion) = ∫⁻ w, f w ∂P := by sorry
