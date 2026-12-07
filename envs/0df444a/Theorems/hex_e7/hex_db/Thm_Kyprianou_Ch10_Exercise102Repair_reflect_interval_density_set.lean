-- Prove2me | Theorems.hex_e7.hex_db.Thm_Kyprianou_Ch10_Exercise102Repair_reflect_interval_density_set
-- name    : Kyprianou.Ch10.Exercise102Repair.reflect_interval_density_set
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T17:58:55.541286+00:00
-- url     : https://prove2.me/theorems/e7db5557-9101-5bd6-9549-aefbfb5fa6a8
-- title:
--   Reflection transfers the killed interval density
-- statement:
--   The endpoint reflection preserves Lebesgue measure and transforms the density on bounded measurable tests.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal Topology
open Kyprianou.Ch08.StageB

theorem Kyprianou.Ch10.Exercise102Repair.reflect_interval_density_set
    (W : ℝ → ℝ) (hW : Measurable W)
    (x a R : ℝ) (ha : R ≤ a) (B : Set ℝ) (hB : MeasurableSet B) :
    let A := (fun z : ℝ => a - z) ⁻¹' (B ∩ Icc (0 : ℝ) R)
    ((volume.restrict (Icc (0 : ℝ) a)).withDensity
      (fun z : ℝ => ENNReal.ofReal (killedIntervalDensity W a (a-x) z))) A =
        ∫⁻ y in B ∩ Icc (0 : ℝ) R,
          ENNReal.ofReal (killedIntervalDensity W a (a-x) (a-y)) := by sorry
