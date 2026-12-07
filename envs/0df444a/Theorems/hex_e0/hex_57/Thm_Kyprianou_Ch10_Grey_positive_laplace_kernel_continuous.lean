-- Prove2me | Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous
-- name    : Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T13:02:14.820188+00:00
-- url     : https://prove2.me/theorems/e05784e4-a618-5a86-8e86-3c626c5d4234
-- title:
--   The positive Laplace kernel is continuous on extended mass
-- statement:
--   Check continuity at finite masses and decay to zero at infinity.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous (q : Time) (hq : 0 < q) :
    Continuous (expNegMass q) ∧ Continuous (fun z : Mass => (expNegMass q z).toReal) := by sorry
