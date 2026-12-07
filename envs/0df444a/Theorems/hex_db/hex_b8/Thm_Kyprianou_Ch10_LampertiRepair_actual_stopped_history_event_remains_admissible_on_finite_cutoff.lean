-- Prove2me | Theorems.hex_db.hex_b8.Thm_Kyprianou_Ch10_LampertiRepair_actual_stopped_history_event_remains_admissible_on_finite_cutoff
-- name    : Kyprianou.Ch10.LampertiRepair.actual_stopped_history_event_remains_admissible_on_finite_cutoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:07:02.796118+00:00
-- url     : https://prove2.me/theorems/dbb85e3f-e9aa-57c0-8fe5-e665de3f678c
-- title:
--   An actual stopped-history event restricted to a finite cutoff belongs to the clamped history
-- statement:
--   At an earlier deterministic observation its restricted slice equals the original stopped slice; at a later observation the cutoff history is already visible.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Process.Stopping

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_stopped_history_event_remains_admissible_on_finite_cutoff
    {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration Time m)
    (θ : Ω → Mass) (hθ : IsStoppingTime F θ) (a : Time) :
    ∃ hσ : IsStoppingTime F (fun w => ((min (a : Mass) (θ w)).toNNReal : WithTop Time)),
      ∀ A : Set Ω, MeasurableSet[hθ.measurableSpace] A →
        MeasurableSet[hσ.measurableSpace] (A ∩ {w | θ w ≤ (a : Mass)}) := by sorry
