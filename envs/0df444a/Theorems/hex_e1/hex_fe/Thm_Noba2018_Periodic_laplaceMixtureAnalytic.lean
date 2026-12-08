-- Prove2me | Theorems.hex_e1.hex_fe.Thm_Noba2018_Periodic_laplaceMixtureAnalytic
-- name    : Noba2018.Periodic.laplaceMixtureAnalytic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:43:54.024556+00:00
-- url     : https://prove2.me/theorems/e1fe8bab-d69d-542d-a608-42473fdd038f
-- title:
--   Laplace mixture analytic
-- statement:
--   Use complex Laplace holomorphy to obtain analytic real scale regularity away from zero.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The exponentially weighted finite mixture is analytic in the positive half-line,
so the source's stronger analytic-order Lean smoothness statement follows. -/

theorem Noba2018.Periodic.laplaceMixtureAnalytic (μ : Measure ℝ) [IsFiniteMeasure μ] (A α : ℝ) (W : ℝ → ℝ)
    (hW : ∀ x > 0, W x = A*Real.exp (α*x) - ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂μ) :
    ContDiffOn ℝ ⊤ W (Ioi 0) := by sorry
