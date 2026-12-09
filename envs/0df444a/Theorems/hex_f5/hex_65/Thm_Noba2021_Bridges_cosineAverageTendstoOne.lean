-- Prove2me | Theorems.hex_f5.hex_65.Thm_Noba2021_Bridges_cosineAverageTendstoOne
-- name    : Noba2021.Bridges.cosineAverageTendstoOne
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:48:32.473414+00:00
-- url     : https://prove2.me/theorems/f5653c01-713a-52c7-8198-0a9a4ca2bd90
-- title:
--   Cesaro cosine deficit tends to one away from zero
-- statement:
--   Integrate the cosine on a growing interval.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.cosineAverageTendstoOne (z : ℝ) (hz : z ≠ 0) :
    Tendsto (fun n : ℕ => ∫⁻ t in Ioc (0:ℝ) ((n:ℝ)+1),
      ENNReal.ofReal ((1-Real.cos (t*z))/((n:ℝ)+1)) ∂volume) atTop (𝓝 1) := by sorry
