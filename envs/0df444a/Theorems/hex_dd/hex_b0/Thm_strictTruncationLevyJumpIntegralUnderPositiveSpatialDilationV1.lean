-- Prove2me | Theorems.hex_dd.hex_b0.Thm_strictTruncationLevyJumpIntegralUnderPositiveSpatialDilationV1
-- name    : strictTruncationLevyJumpIntegralUnderPositiveSpatialDilationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:35:41.251156+00:00
-- url     : https://prove2.me/theorems/ddb01e0f-0d60-59a3-85b5-8001a0f06faf
-- title:
--   Lévy exponent jump integral under spatial dilation
-- statement:
--   The strict-truncation jump integral of a spatially dilated Lévy measure is the original jump integral at the dilated Fourier variable, less the exact linear drift compensation.
-- source:
--   Lévy–Khintchine spatial scaling; Kyprianou (2006), Exercise 7.4(iv).

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem strictTruncationLevyJumpIntegralUnderPositiveSpatialDilationV1
    (ν : Measure ℝ) (r θ : ℝ)
    (hJ : Integrable
      (fun z : ℝ => (if |r*z| < 1 then r*z else 0) - r*(if |z| < 1 then z else 0)) ν)
    (hK : Integrable (fun z : ℝ => Complex.exp (Complex.I*(↑((r*θ)*z):ℂ)) - 1 -
      Complex.I*(↑((r*θ)*(if |z| < 1 then z else 0)):ℂ)) ν) :
    let T (z : ℝ) := if |z| < 1 then z else 0
    let K (ξ z : ℝ) := Complex.exp (Complex.I*(↑(ξ*z):ℂ)) - 1 - Complex.I*(↑(ξ*T z):ℂ)
    (∫ z, K θ z ∂(ν.map (fun z : ℝ => r*z))) =
      (∫ z, K (r*θ) z ∂ν) -
        Complex.I*(↑(θ*(∫ z, T (r*z)-r*T z ∂ν)):ℂ) := by sorry
