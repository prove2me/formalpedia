-- Prove2me | Theorems.hex_ec.hex_cc.Thm_BareFunction_aestronglyMeasurable_pi_component
-- name    : BareFunction.aestronglyMeasurable_pi_component
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:32:49.28377+00:00
-- url     : https://prove2.me/theorems/ecccc0be-6e0d-5028-9847-e211d54e5d98
-- title:
--   Bare Function: aestrongly Measurable pi component
-- statement:
--   Each component of a Pi-valued AEStronglyMeasurable function is AEStronglyMeasurable.
--   For `Fin d → ℝ` (NOT `EuclideanSpace`), `continuous_apply` works directly.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/LpFunctionToolkit.lean#L252-L255
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/LpFunctionToolkit.lean#L252-L255

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_80.hex_0f.Def_DeGiorgi_LpFunctionToolkit
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
open BareFunction
variable {d : ℕ}

theorem BareFunction.aestronglyMeasurable_pi_component
    {F : α → (Fin d → ℝ)} (hF : AEStronglyMeasurable F μ) (i : Fin d) :
    AEStronglyMeasurable (fun x => F x i) μ := by sorry
