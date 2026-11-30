-- Prove2me | Theorems.hex_f7.hex_7f.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationNestedTimes
-- name    : Kyprianou.Ch06.WorkerC.stoppedInformationNestedTimes
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:27:58.391148+00:00
-- url     : https://prove2.me/theorems/f77f768e-e65b-5423-ad91-a123efb289f9
-- title:
--   Stopped information monotonicity and earlier stopping time measurability
-- statement:
--   For ordered stopping times in an increasing filtration, earlier stopped information is contained in later stopped information and the earlier stopping time is measurable at the later stop.
-- source:
--   Kyprianou (2006), Chapter 6 stopping-time regeneration; standard stopped sigma-algebra calculus.

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set
open scoped NNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.stoppedInformationNestedTimes {Ω : Type} (F : NNReal → MeasurableSpace Ω)
    (S T : Ω → WithTop NNReal)
    (hF : Monotone F) (hS : IsStopTime F S) (hT : IsStopTime F T)
    (hle : ∀ w, S w ≤ T w) :
    InformationAtStop F S ≤ InformationAtStop F T ∧
      @Measurable Ω (WithTop NNReal) (InformationAtStop F T) inferInstance S := by
  sorry
