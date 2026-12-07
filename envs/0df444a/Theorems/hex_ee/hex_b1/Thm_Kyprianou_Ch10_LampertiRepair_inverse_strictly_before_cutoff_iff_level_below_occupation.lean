-- Prove2me | Theorems.hex_ee.hex_b1.Thm_Kyprianou_Ch10_LampertiRepair_inverse_strictly_before_cutoff_iff_level_below_occupation
-- name    : Kyprianou.Ch10.LampertiRepair.inverse_strictly_before_cutoff_iff_level_below_occupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:28:35.551504+00:00
-- url     : https://prove2.me/theorems/eeb13742-27c6-568f-b861-3e7c63cea263
-- title:
--   The strict inverse is before a cutoff precisely below its occupation
-- statement:
--   The occupation at a strict lower level already exceeds it on an earlier prefix; the converse uses a strict witness before the cutoff.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.inverse_strictly_before_cutoff_iff_level_below_occupation
    (Y : Time → Unit → Mass) (u : Mass) (t : Time) :
    Clock.inverse (Clock.occupation Y ()) u < (t : Mass) ↔
      u < Clock.occupation Y () t := by sorry
