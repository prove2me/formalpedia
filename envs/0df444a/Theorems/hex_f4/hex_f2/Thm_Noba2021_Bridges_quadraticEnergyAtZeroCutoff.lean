-- Prove2me | Theorems.hex_f4.hex_f2.Thm_Noba2021_Bridges_quadraticEnergyAtZeroCutoff
-- name    : Noba2021.Bridges.quadraticEnergyAtZeroCutoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:11:14.292694+00:00
-- url     : https://prove2.me/theorems/f4f21617-9827-575c-8b65-7570c8cc5bdf
-- title:
--   Quadratic jump energy vanishes as the cutoff decreases to zero
-- statement:
--   The squared jump restricted to shrinking neighborhoods is bounded by the integrable Lévy quadratic energy and converges pointwise to zero.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.quadraticEnergyAtZeroCutoff (ν : Measure ℝ)
    (hν : IntegrableOn (fun z : ℝ => z^2) {z : ℝ | |z|<1} ν) :
    Tendsto (fun η : ℝ => ∫ z in {z : ℝ | |z|<η}, z^2 ∂ν)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by sorry
