-- Prove2me | Theorems.hex_f7.hex_1f.Thm_Noba2021_Bridges_cashCellErrorDominated
-- name    : Noba2021.Bridges.cashCellErrorDominated
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:05.276732+00:00
-- url     : https://prove2.me/theorems/f71ff6d1-54b3-53be-95f2-7f6b14871d66
-- title:
--   Uniform control-cell payoff error bounded by the regulator increments
-- statement:
--   The slope-constrained payoff bounds each discrete control discrepancy by a fixed multiple of the total dividend and injection mass in the cell.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Mathlib
open MeasureTheory Set Filter Noba2021
set_option autoImplicit false

theorem Noba2021.Bridges.cashCellErrorDominated (w : ℝ → ℝ) (β : ℝ) (hβ : 1≤β) (hw : Slopes w β)
    (y l r : ℝ) (hl : 0≤l) (hr : 0≤r) :
    |w y-w (y+l-r)+l-β*r| ≤ 2*β*(l+r) := by sorry
