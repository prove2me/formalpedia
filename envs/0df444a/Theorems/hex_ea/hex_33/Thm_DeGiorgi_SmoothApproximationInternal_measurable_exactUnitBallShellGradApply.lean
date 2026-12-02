-- Prove2me | Theorems.hex_ea.hex_33.Thm_DeGiorgi_SmoothApproximationInternal_measurable_exactUnitBallShellGradApply
-- name    : DeGiorgi.SmoothApproximationInternal.measurable_exactUnitBallShellGradApply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:16:59.132158+00:00
-- url     : https://prove2.me/theorems/ea33822c-0b0b-5184-b280-e1ec9842259e
-- title:
--   Smooth Approximation Internal: measurable exact Unit Ball Shell Grad Apply
-- statement:
--   The Smooth Approximation Internal construction uses the measurable exact Unit Ball Shell Grad Apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L581-L589
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L581-L589

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]

theorem DeGiorgi.SmoothApproximationInternal.measurable_exactUnitBallShellGradApply
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (i : Fin d) :
    Measurable (exactUnitBallShellGradApply (d := d) ψ i) := by sorry
