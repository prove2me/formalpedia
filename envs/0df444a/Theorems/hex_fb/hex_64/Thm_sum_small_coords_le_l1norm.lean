-- Prove2me | Theorems.hex_fb.hex_64.Thm_sum_small_coords_le_l1norm
-- name    : sum_small_coords_le_l1norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:50:29.885112+00:00
-- url     : https://prove2.me/theorems/fb64bf71-7b70-5dcf-b68b-4f07065bbaff
-- title:
--   sum small coords le l1norm: sum small coords le l1norm
-- statement:
--   Sum over small coordinates is at most the full ℓ₁ norm
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean#L1201-L1206
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/CoveringNumber.lean#L1201-L1206

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Nat.WithBot
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Normed.Lp.PiLp
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
set_option autoImplicit false
open Finset BigOperators Real MeasureTheory ProbabilityTheory
variable {d : ℕ}

theorem sum_small_coords_le_l1norm (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    ∑ j ∈ (largeCoords θ τ)ᶜ, ‖θ j‖ ≤ l1norm θ := by sorry
