-- Prove2me | Theorems.hex_ff.hex_f8.Thm_Kyprianou_Ch10_LampertiRepair_strict_negative_clock_on_observed_paths
-- name    : Kyprianou.Ch10.LampertiRepair.strict_negative_clock_on_observed_paths
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:41:52.443463+00:00
-- url     : https://prove2.me/theorems/fff88784-880a-5017-9815-df07e1157fc3
-- title:
--   A measurable coordinate readout gives the first strict negative passage
-- statement:
--   Rational right observations detect every negative entry on right-continuous paths, including strict entry at time zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.strict_negative_clock_on_observed_paths :
    ∃ c : (Time → ℝ) → Mass, Measurable c ∧
      ∀ p : Time → ℝ, (∀ t, ContinuousWithinAt p (Ici t) t) →
        c p = Levy.firstStrictNegative (fun t (_ : Unit) => p t) () := by sorry
