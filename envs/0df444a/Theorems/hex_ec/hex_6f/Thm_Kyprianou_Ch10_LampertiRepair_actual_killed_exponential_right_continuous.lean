-- Prove2me | Theorems.hex_ec.hex_6f.Thm_Kyprianou_Ch10_LampertiRepair_actual_killed_exponential_right_continuous
-- name    : Kyprianou.Ch10.LampertiRepair.actual_killed_exponential_right_continuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T13:42:33.402281+00:00
-- url     : https://prove2.me/theorems/ec6f9b40-28d7-52ec-a50c-582bfe4d83a2
-- title:
--   Actual killed Lévy exponential tests are right-continuous
-- statement:
--   Right continuity of the raw path preserves the exponential; the external cemetery indicator is zero on and after killing.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.actual_killed_exponential_right_continuous {Ω : Type*} (X : Time → Ω → ℝ)
    (hX : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (kill : Ω → Mass) (q : Time) (c : ℝ) (w : Ω) (t : Time) :
    ContinuousWithinAt (fun (s : Time) => Real.exp (-((s : ℝ)*c)) *
      (if (s : Mass) < kill w then Real.exp (-((q : ℝ)*X s w)) else 0)) (Ici t) t := by sorry
