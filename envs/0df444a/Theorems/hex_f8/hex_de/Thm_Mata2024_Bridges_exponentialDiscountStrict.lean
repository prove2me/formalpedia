-- Prove2me | Theorems.hex_f8.hex_de.Thm_Mata2024_Bridges_exponentialDiscountStrict
-- name    : Mata2024.Bridges.exponentialDiscountStrict
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:09:25.841976+00:00
-- url     : https://prove2.me/theorems/f8de517c-f7bf-57fd-8dbd-5c9888b6f78a
-- title:
--   Strictly subunit discount of an exponential holding time
-- statement:
--   A strictly positive exponential holding time has expected positive discount strictly below one.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.exponentialDiscountStrict (q rate : ℝ) (hq : 0 < q) (hl : 0 < rate) :
    (∫⁻ t, ENNReal.ofReal (Real.exp (-q*t)) ∂expMeasure rate) < 1 := by sorry
