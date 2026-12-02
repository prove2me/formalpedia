-- Prove2me | Theorems.hex_e6.hex_cd.Thm_BareFunction_memLp_pi_component
-- name    : BareFunction.memLp_pi_component
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:32:51.210753+00:00
-- url     : https://prove2.me/theorems/e6cd62ea-2d02-522b-a469-8cbdeb53dda2
-- title:
--   Bare Function: mem Lp pi component
-- statement:
--   For `F : α → (Fin d → ℝ)` in Lp, each component is in Lp.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/LpFunctionToolkit.lean#L272-L276
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/LpFunctionToolkit.lean#L272-L276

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

theorem BareFunction.memLp_pi_component
    {p : ℝ≥0∞} {F : α → (Fin d → ℝ)} (hF : MemLp F p μ) (i : Fin d) :
    MemLp (fun x => F x i) p μ := by sorry
