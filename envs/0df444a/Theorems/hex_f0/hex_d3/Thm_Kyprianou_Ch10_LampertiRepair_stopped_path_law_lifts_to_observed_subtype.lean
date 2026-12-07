-- Prove2me | Theorems.hex_f0.hex_d3.Thm_Kyprianou_Ch10_LampertiRepair_stopped_path_law_lifts_to_observed_subtype
-- name    : Kyprianou.Ch10.LampertiRepair.stopped_path_law_lifts_to_observed_subtype
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:30:00.833298+00:00
-- url     : https://prove2.me/theorems/f0d3c26a-ef50-5ff1-a0d7-01964b901eea
-- title:
--   The stopped product law lifts to the exact observed path subtype
-- statement:
--   The coordinate sigma algebra is induced by the inclusion, so the common unrestricted pushforward uniquely determines the subtype law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Prod

open MeasureTheory Set
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.stopped_path_law_lifts_to_observed_subtype {Ω S V K : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace V] [MeasurableSpace K] (C : Set V)
    (R : Measure Ω) (M : Measure S) [IsFiniteMeasure M]
    (Q : Measure C) [IsProbabilityMeasure Q] (E : Measure K) [IsProbabilityMeasure E]
    (H : Ω → S) (W : Ω → C) (k : Ω → K)
    (hH : Measurable H) (hW : Measurable W) (hk : Measurable k)
    (hJ : R.map (fun w => ((H w,(W w : V)),k w)) =
      (M.prod (Q.map (Subtype.val : C → V))).prod E) :
    R.map (fun w => ((H w,W w),k w)) = (M.prod Q).prod E := by sorry
