-- Prove2me | Theorems.hex_df.hex_ae.Thm_Mata2024_Bridges_uniformCharacteristicBoundAtGenerator
-- name    : Mata2024.Bridges.uniformCharacteristicBoundAtGenerator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:59:25.911499+00:00
-- url     : https://prove2.me/theorems/dfaefe9d-c3f3-52be-859a-1909ca35499e
-- title:
--   UniformCharacteristicBoundAtGenerator
-- statement:
--   Differentiate the temporal characteristic exponential at zero to bound the complete exponent.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open Set Filter Complex
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.uniformCharacteristicBoundAtGenerator (c : ℂ) (B : ℝ)
    (h : ∀ t : ℝ≥0, ‖Complex.exp (((t:ℝ):ℂ)*c)-1‖ ≤ B*(t:ℝ)) :
    ‖c‖ ≤ B := by sorry
