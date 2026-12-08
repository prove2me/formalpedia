-- Prove2me | Theorems.hex_ee.hex_74.Thm_Noba2018_Periodic_Bridges_rightPrimitiveAverageLimit
-- name    : Noba2018.Periodic.Bridges.rightPrimitiveAverageLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:36:19.851939+00:00
-- url     : https://prove2.me/theorems/ee7479fa-4ef6-599c-9e8a-e7725f7d5823
-- title:
--   Right limit of a primitive average
-- statement:
--   Compare the integral average with the limiting constant using uniform bounds near the endpoint.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic
open MeasureTheory Set Filter intervalIntegral
open scoped Topology Interval
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.rightPrimitiveAverageLimit (f : ℝ → ℝ) (c : ℝ)
    (hI : ∀ x > 0, IntervalIntegrable f volume 0 x)
    (hc : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    Tendsto (fun x : ℝ => (∫ y in (0 : ℝ)..x, f y)/x)
      (𝓝[>] (0 : ℝ)) (𝓝 c) := by sorry
