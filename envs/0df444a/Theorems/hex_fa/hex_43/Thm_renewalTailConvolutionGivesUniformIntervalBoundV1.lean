-- Prove2me | Theorems.hex_fa.hex_43.Thm_renewalTailConvolutionGivesUniformIntervalBoundV1
-- name    : renewalTailConvolutionGivesUniformIntervalBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T17:03:28.365129+00:00
-- url     : https://prove2.me/theorems/fa43a334-fe93-51c0-903c-95d3f50916bd
-- title:
--   Uniform interval bound from normalized renewal and residual convolution
-- statement:
--   The product of a moving renewal interval and a fixed residual interval maps into a Lebesgue interval of twice the width.
-- source:
--   Kyprianou Chapter 7 Theorem 7.6

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem renewalTailConvolutionGivesUniformIntervalBoundV1
    (U H : Measure ℝ) [SFinite H]
    (hNorm : Measure.map (fun z : ℝ × ℝ => z.1 + z.2) (U.prod H) =
      volume.restrict (Ici (0:ℝ))) (x h : ℝ) (hh : 0 < h) :
    U (Ioc x (x+h)) * H (Icc 0 h) ≤ ENNReal.ofReal (2*h) := by sorry
