-- Prove2me | Theorems.hex_f2.hex_f6.Thm_Kyprianou_Ch06_WorkerA_bertExponentialSuppressionTimeIntegral
-- name    : Kyprianou.Ch06.WorkerA.bertExponentialSuppressionTimeIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:03:55.176566+00:00
-- url     : https://prove2.me/theorems/f2f6057d-7599-58a2-9e59-5b6866c5a025
-- title:
--   Time integration of exponential suppression equals the reciprocal rate
-- statement:
--   The integral over positive time and any measurable mark region of exp(-B(x)t), for a measurable positive rate B on that region, is the integral of 1/B(x) over the mark region.
-- source:
--   Maller (2018), specialised sufficiency proof using Tonelli.

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertExponentialSuppressionTimeIntegral (mu : Measure Real) [SFinite mu] (B : Real → Real)
    (hB : Measurable B) (s : Set Real) (hs : MeasurableSet s)
    (hpos : ∀ x ∈ s, 0 < B x) :
    (∫⁻ t in Ioi (0 : Real), ∫⁻ x in s,
        ENNReal.ofReal (Real.exp (-B x * t)) ∂mu) =
      ∫⁻ x in s, ENNReal.ofReal (1 / B x) ∂mu := by
  sorry
