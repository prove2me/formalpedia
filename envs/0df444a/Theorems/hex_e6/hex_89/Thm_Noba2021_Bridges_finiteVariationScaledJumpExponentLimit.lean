-- Prove2me | Theorems.hex_e6.hex_89.Thm_Noba2021_Bridges_finiteVariationScaledJumpExponentLimit
-- name    : Noba2021.Bridges.finiteVariationScaledJumpExponentLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:25.209899+00:00
-- url     : https://prove2.me/theorems/e68961a5-5570-5160-afd1-721ec20883da
-- title:
--   Scaled pure-jump part of the finite-variation characteristic exponent vanishes
-- statement:
--   Dominated convergence uses absolute jump integrability and the uniform bound on the oscillatory characteristic integrand.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.finiteVariationScaledJumpExponentLimit (ν : Measure ℝ) (hν : Integrable (fun z : ℝ => |z|) ν) (ξ : ℝ) :
    Tendsto (fun t : ℝ => (t:ℂ)*(∫ z, Complex.exp (Complex.I*((ξ*z/t:ℝ):ℂ))-1 ∂ν))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by sorry
