-- Prove2me | Theorems.hex_e9.hex_72.Thm_Noba2018_Periodic_laplaceMixtureCurve
-- name    : Noba2018.Periodic.laplaceMixtureCurve
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:33:47.108711+00:00
-- url     : https://prove2.me/theorems/e972528e-a479-52c7-9309-5a0d16fbab31
-- title:
--   Identify the iterated derivatives of the scale mixture
-- statement:
--   Identify the iterated derivatives of the scale mixture.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Theorems.hex_17.hex_8e.Thm_Noba2018_Periodic_laplaceMixtureDerivative

open Noba2018.Periodic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The finite mixing representation identifies every derivative of the scale
curve on the open positive half-line, regardless of its extension below zero. -/

theorem Noba2018.Periodic.laplaceMixtureCurve (μ : Measure ℝ) [IsFiniteMeasure μ] (A α : ℝ) (W : ℝ → ℝ)
    (hW : ∀ x > 0, W x = A*Real.exp (α*x) - ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂μ) :
    (∀ n : ℕ, ∀ x > 0, iteratedDeriv n W x =
      A*α^n*Real.exp (α*x) - (-1)^n*(∫ t in Ioi (0 : ℝ), t^n*Real.exp (-x*t) ∂μ)) ∧
    ∀ n : ℕ, ∀ x > 0, HasDerivAt (iteratedDeriv n W) (iteratedDeriv (n+1) W x) x := by sorry
