-- Prove2me | Theorems.hex_f5.hex_2b.Thm_Kyprianou_Ch08_StageB_shifted_future_trace_product_lift
-- name    : Kyprianou.Ch08.StageB.shifted_future_trace_product_lift
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:16:12.192303+00:00
-- url     : https://prove2.me/theorems/f52be68c-cbb2-57f9-a425-03107f4f7de2
-- title:
--   Lift a shifted-path product law to its measurable trace
-- statement:
--   If original and restarted paths lie in a subset equipped with its trace sigma-algebra, their stopped-observable product law lifts to the subset without requiring the subset to be measurable in the ambient path space.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Prod

set_option autoImplicit false
open Set MeasureTheory

theorem Kyprianou.Ch08.StageB.shifted_future_trace_product_lift {Ω Ω' A E : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace A] [MeasurableSpace E] {S : Set E}
    (μ : Measure Ω) [SFinite μ] (P : Measure Ω') [SFinite P]
    (H : Ω → A) (Y : Ω → S) (X : Ω' → S)
    (hH : Measurable H) (hY : Measurable Y) (hX : Measurable X)
    (h : Measure.map (fun w => (H w, (Y w : E))) μ =
      (Measure.map H μ).prod (Measure.map (fun w => (X w : E)) P)) :
    Measure.map (fun w => (H w, Y w)) μ =
      (Measure.map H μ).prod (Measure.map X P) := by sorry
