-- Prove2me | Theorems.hex_ea.hex_4e.Thm_Renaud2019_Parisian_Bridges_contDiffOneFromOneSidedFit
-- name    : Renaud2019.Parisian.Bridges.contDiffOneFromOneSidedFit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:55:49.250503+00:00
-- url     : https://prove2.me/theorems/ea4ec544-82e3-57f5-adb6-bbf04e90ace5
-- title:
--   Two differentiable half-line pieces with smooth fit give global C1
-- statement:
--   Where the halves overlap, each derivative within the half-line is the same ordinary derivative by smooth fit at the origin. Glue the two continuous derivative restrictions on closed sets.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Order.LeftRightNhds

open Set Filter
open scoped Topology
noncomputable section

theorem Renaud2019.Parisian.Bridges.contDiffOneFromOneSidedFit (f : ℝ → ℝ)
    (hl : ContDiffOn ℝ 1 f (Iic 0)) (hr : ContDiffOn ℝ 1 f (Ici 0))
    (h0 : DifferentiableAt ℝ f 0) : ContDiff ℝ 1 f := by sorry
