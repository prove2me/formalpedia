-- Prove2me | Theorems.hex_f5.hex_2b.Thm_Kyprianou_Ch05_WorkerG_restrictedMapOfPreimage
-- name    : Kyprianou.Ch05.WorkerG.restrictedMapOfPreimage
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:29.792032+00:00
-- url     : https://prove2.me/theorems/f52be790-f346-5d56-ade2-eb886358aabb
-- title:
--   Restricted map of preimage
-- statement:
--   A restricted map transports an additional measurable event in the target.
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

theorem Kyprianou.Ch05.WorkerG.restrictedMapOfPreimage
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (D : Set Ω) (Z : Ω → E)
    (hZ : Measurable Z) (C : Set E) (hC : MeasurableSet C) :
    (P.restrict (D ∩ Z ⁻¹' C)).map Z =
      ((P.restrict D).map Z).restrict C := by sorry
