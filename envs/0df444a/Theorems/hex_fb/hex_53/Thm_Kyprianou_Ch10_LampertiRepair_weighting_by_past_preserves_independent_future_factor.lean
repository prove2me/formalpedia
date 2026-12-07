-- Prove2me | Theorems.hex_fb.hex_53.Thm_Kyprianou_Ch10_LampertiRepair_weighting_by_past_preserves_independent_future_factor
-- name    : Kyprianou.Ch10.LampertiRepair.weighting_by_past_preserves_independent_future_factor
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T02:27:23.673519+00:00
-- url     : https://prove2.me/theorems/fb53c682-dfea-59b7-b100-1b757012492b
-- title:
--   Weighting by past data preserves an independent future law
-- statement:
--   Push the past-measurable density through the observation map and use independence to separate the unchanged future factor.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.weighting_by_past_preserves_independent_future_factor
    {Ω S D : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace D]
    (P : Measure Ω) [IsFiniteMeasure P] (past : Ω → S) (future : Ω → D)
    (hp : Measurable past) (hf : Measurable future) (hI : IndepFun past future P)
    (w : S → ℝ≥0∞) (hw : Measurable w) :
    (P.withDensity (w ∘ past)).map (fun x => (past x,future x)) =
      ((P.map past).withDensity w).prod (P.map future) := by sorry
