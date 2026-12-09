-- Prove2me | Theorems.hex_eb.hex_88.Thm_Noba2021_Bridges_uniformAffineJumpEnvelope
-- name    : Noba2021.Bridges.uniformAffineJumpEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:58:02.977467+00:00
-- url     : https://prove2.me/theorems/eb885473-0c6f-56fc-8576-5adff9921299
-- title:
--   Uniform affine bound for compensated jumps
-- statement:
--   Linear growth of the test function and a local derivative bound give a common affine tail envelope.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.uniformAffineJumpEnvelope (f k : ℝ → ℝ) (x₀ r B C D : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (hf : ∀ x, |f x| ≤ B*|x|+C)
    (hk : ∀ x, |x-x₀| < r → |k x| ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x z, |x-x₀| < r →
      |f (x+z)-f x-(if |z| < 1 then k x*z else 0)| ≤ K*(1+|z|) := by sorry
