-- Prove2me | Theorems.hex_ef.hex_9c.Thm_Kyprianou_Ch10_LampertiRepair_actual_physical_exponential_compensator_integrable_at_finite_total_occupation
-- name    : Kyprianou.Ch10.LampertiRepair.actual_physical_exponential_compensator_integrable_at_finite_total_occupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:19:01.04948+00:00
-- url     : https://prove2.me/theorems/ef9c935d-f368-566d-ae18-4618c8f6485c
-- title:
--   The signed physical compensator is absolutely integrable at finite total occupation
-- statement:
--   Its absolute value is bounded by the absolute coefficient times the original population.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_physical_exponential_compensator_integrable_at_finite_total_occupation (Y : Time → Mass) (hY : Measurable Y) (q : Time) (c : ℝ)
    (hInt : (∫⁻ s in Ici (0 : ℝ), Y s.toNNReal ∂volume) ≠ ⊤) :
    IntegrableOn (fun r : ℝ => (Y r.toNNReal).toReal *
        (c * Real.exp (-((q : ℝ)*(Y r.toNNReal).toReal)))) (Ioi 0) volume := by sorry
