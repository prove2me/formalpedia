-- Prove2me | Theorems.hex_f9.hex_59.Thm_Mata2024_Bridges_stieltjesTranslatedSegment
-- name    : Mata2024.Bridges.stieltjesTranslatedSegment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:24:14.874532+00:00
-- url     : https://prove2.me/theorems/f95989f9-bef0-5c32-b83e-22558600bfc2
-- title:
--   Translate the half-open regulator segment measure
-- statement:
--   The measure restricted to a leg excludes its end atom and has the explicit cumulative left-limit formula.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.stieltjesTranslatedSegment (A : StieltjesFunction ℝ) (hA : ∀ t < 0, A t = 0)
    (τ σ : ℝ) (hτσ : τ < σ) :
    let μ := (A.measure.restrict (Iio (σ-τ))).map (fun t => τ+t)
    μ ((Ico τ σ)ᶜ) = 0 ∧
      ∀ t : ℝ, μ (Iic t) = if t < σ then ENNReal.ofReal (A (t-τ))
          else ENNReal.ofReal (leftLim A (σ-τ)) := by sorry
