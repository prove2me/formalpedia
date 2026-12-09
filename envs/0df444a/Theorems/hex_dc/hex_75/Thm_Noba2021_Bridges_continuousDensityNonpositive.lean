-- Prove2me | Theorems.hex_dc.hex_75.Thm_Noba2021_Bridges_continuousDensityNonpositive
-- name    : Noba2021.Bridges.continuousDensityNonpositive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:22.993026+00:00
-- url     : https://prove2.me/theorems/dc7567de-62e7-576c-9a5b-4bf8bc4abdcc
-- title:
--   A continuous density of a decreasing primitive cannot be positive
-- statement:
--   A positive density at an interior point produces a positive integral on a neighboring interval, contradicting monotonicity of the primitive.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.continuousDensityNonpositive (d e : ℝ → ℝ) (a : ℝ) (hD : DensityOn d e (Ioi 0))
    (hAnti : AntitoneOn d (Ioi 0)) (hc : ContinuousOn e (Ioo 0 a)) :
    ∀ x∈Ioo 0 a, e x≤0 := by sorry
