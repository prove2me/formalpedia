-- Prove2me | Theorems.hex_e9.hex_42.Thm_Kyprianou_Ch06_WorkerC_noncontactClockImageCountable
-- name    : Kyprianou.Ch06.WorkerC.noncontactClockImageCountable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:28:34.692131+00:00
-- url     : https://prove2.me/theorems/e94271c6-fafc-5927-bc06-f99424e817b6
-- title:
--   Countable local-time levels of noncontact instants
-- statement:
--   For a right-continuous path with finite running suprema and a maximum-supported Stieltjes clock, the image of the noncontact times under the clock is countable.
-- source:
--   Kyprianou Chapter 6, Corollary 6.11

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- The local-time levels of noncontact instants form a countable set.
Every noncontact instant has an interval immediately to its right on
which the clock is constant. -/

theorem Kyprianou.Ch06.WorkerC.noncontactClockImageCountable {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega)
    (hX : ∀ t, ContinuousWithinAt (fun r => X r w) (Ici t) t)
    (hb : ∀ t, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hL : HasLocalTimeSupportAtMaximum X L w) :
    ((fun t => L t w) '' (MaximumContactTimes X w)ᶜ).Countable := by
  sorry
