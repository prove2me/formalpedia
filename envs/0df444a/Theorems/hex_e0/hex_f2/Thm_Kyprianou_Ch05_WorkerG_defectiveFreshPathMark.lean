-- Prove2me | Theorems.hex_e0.hex_f2.Thm_Kyprianou_Ch05_WorkerG_defectiveFreshPathMark
-- name    : Kyprianou.Ch05.WorkerG.defectiveFreshPathMark
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:32.394442+00:00
-- url     : https://prove2.me/theorems/e0f2a571-81da-560e-9ed8-ab5ab44016ad
-- title:
--   Defective fresh path mark
-- statement:
--   Extract the next-record mark law from a fresh path on a live prefix.
-- source:
--   Kyprianou (2006), Exercise 5.2; source-bound defective ladder-record renewal proof

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open MeasureTheory Set Function Filter ProbabilityTheory
open Kyprianou.Ch05
attribute [local instance] Classical.propDecidable

theorem Kyprianou.Ch05.WorkerG.defectiveFreshPathMark
    {E : Type} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (η F : Measure ℝ) [SFinite η] [IsProbabilityMeasure F]
    (r : ENNReal) (C : Set E) (j : E → ℝ) (hj : Measurable j)
    (hMark : (μ.restrict C).map j = r • F) :
    ((η.prod μ).restrict (univ ×ˢ C)).map (fun p => (p.1,j p.2)) =
      (r • η).prod F := by sorry
