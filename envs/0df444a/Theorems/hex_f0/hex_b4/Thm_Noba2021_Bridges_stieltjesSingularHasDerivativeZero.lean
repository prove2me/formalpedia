-- Prove2me | Theorems.hex_f0.hex_b4.Thm_Noba2021_Bridges_stieltjesSingularHasDerivativeZero
-- name    : Noba2021.Bridges.stieltjesSingularHasDerivativeZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:11.249374+00:00
-- url     : https://prove2.me/theorems/f0b4f638-0750-5216-9fbd-ffec1063681f
-- title:
--   Singular Stieltjes function has derivative zero Lebesgue almost everywhere
-- statement:
--   The derivative is the Radon–Nikodym density, which vanishes for a singular measure.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.stieltjesSingularHasDerivativeZero (A : StieltjesFunction ℝ) (h : A.measure ⟂ₘ (volume : Measure ℝ)) :
    ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt A 0 t := by sorry
