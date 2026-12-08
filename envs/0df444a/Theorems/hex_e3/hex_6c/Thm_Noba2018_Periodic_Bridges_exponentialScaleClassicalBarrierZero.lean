-- Prove2me | Theorems.hex_e3.hex_6c.Thm_Noba2018_Periodic_Bridges_exponentialScaleClassicalBarrierZero
-- name    : Noba2018.Periodic.Bridges.exponentialScaleClassicalBarrierZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:10.137072+00:00
-- url     : https://prove2.me/theorems/e36cc443-f98d-5db4-9dc5-13856f9e912b
-- title:
--   An exponential scale has classical barrier zero
-- statement:
--   For a positive-drift exponential scale, its derivative is strictly increasing on positive reserves and its limiting right derivative is minimal at zero; hence the classical dividend barrier is zero.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction

open MeasureTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.exponentialScaleClassicalBarrierZero (q c : ℝ) (hq : 0 < q) (hc : 0 < c) (W : ℝ → ℝ)
    (hW : ∀ x : ℝ, W x = if x < 0 then 0 else Real.exp (q*x/c)/c) :
    cstar W = 0 := by sorry
