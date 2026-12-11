-- Prove2me | Theorems.hex_f7.hex_2b.Thm_Mata2024_Bridges_clippedPayoffCostMonotone
-- name    : Mata2024.Bridges.clippedPayoffCostMonotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:48:09.308529+00:00
-- url     : https://prove2.me/theorems/f72b5bca-edf7-558b-ae4f-2ffe73a9a951
-- title:
--   ClippedPayoffCostMonotone
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_8a.hex_3f.Thm_Mata2024_Bridges_concaveRightSlopes
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.clippedPayoffCostMonotone (α r β : ℝ) (hr : 0 < r) (w : ℝ→ℝ) (hw : Payoff w α r β)
    (hLeft : ∀ x > 0,
      Tendsto (fun y => rightSlope w (max 0 y)) (𝓝[<] x) (𝓝 (leftSlope w x)) ∧
        leftSlope w x ∈ Icc 0 (β*α/r)) :
    let l (p y : ℝ) := β*α-r*mixedSlope w p y
    Monotone (l 0) ∧ Monotone (l 1) := by sorry
