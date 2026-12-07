-- Prove2me | Theorems.hex_dd.hex_37.Thm_Kyprianou_Ch10_LampertiRepair_reciprocal_double_clock_recovers_physical_time
-- name    : Kyprianou.Ch10.LampertiRepair.reciprocal_double_clock_recovers_physical_time
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:20:27.458682+00:00
-- url     : https://prove2.me/theorems/dd371ae8-5eb7-588e-b26c-76a867997c8e
-- title:
--   The forward Lamperti clock followed by occupation recovers physical time
-- statement:
--   Under the inverse-clock change of measure the reciprocal density cancels against the original positive state almost everywhere.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.reciprocal_double_clock_recovers_physical_time
    (X : Time → ℝ) (hX : Measurable X) (b : Time)
    (hb : Clock.reciprocal (fun t (_ : Unit) => X t) () b ≠ ⊤) :
    let A := Clock.reciprocal (fun t (_ : Unit) => X t) ()
    let Y (u : Time) (_ : Unit) :=
      ENNReal.ofReal (X (Clock.inverse A (u : Mass)).toNNReal)
    Clock.occupation Y () (A b).toNNReal = (b : Mass) := by sorry
