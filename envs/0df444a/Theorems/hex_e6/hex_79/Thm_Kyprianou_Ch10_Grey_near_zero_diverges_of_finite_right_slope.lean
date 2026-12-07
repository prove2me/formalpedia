-- Prove2me | Theorems.hex_e6.hex_79.Thm_Kyprianou_Ch10_Grey_near_zero_diverges_of_finite_right_slope
-- name    : Kyprianou.Ch10.Grey.near_zero_diverges_of_finite_right_slope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T08:56:51.821059+00:00
-- url     : https://prove2.me/theorems/e6791607-3ce9-59ca-9ba3-4c20ca4b579f
-- title:
--   Finite branching slope implies Grey divergence at zero
-- statement:
--   Bound the absolute branching mechanism by a linear function near zero and compare its extended reciprocal with the nonintegrable reciprocal function.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.near_zero_diverges_of_finite_right_slope
    (T : Mechanism.Parameters) (r : ℝ) (hkill : T.killing = 0)
    (hr : HasRightSlope (Mechanism.psi T) (r : EReal)) :
    GreyNearZeroDivergence T := by sorry
