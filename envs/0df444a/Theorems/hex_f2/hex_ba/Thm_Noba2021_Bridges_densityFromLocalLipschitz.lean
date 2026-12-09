-- Prove2me | Theorems.hex_f2.hex_ba.Thm_Noba2021_Bridges_densityFromLocalLipschitz
-- name    : Noba2021.Bridges.densityFromLocalLipschitz
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:58:20.235827+00:00
-- url     : https://prove2.me/theorems/f2bad31c-e4d4-5c56-93b9-afe9af680269
-- title:
--   Local Lipschitz continuity gives a locally bounded derivative density
-- statement:
--   Restrict to compact subintervals for absolute continuity and use local Lipschitz bounds for the derivative.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.densityFromLocalLipschitz (f : ℝ → ℝ) (hf : LocallyLipschitzOn (Ioi 0) f) :
    DensityOn f (deriv f) (Ioi 0) := by sorry
