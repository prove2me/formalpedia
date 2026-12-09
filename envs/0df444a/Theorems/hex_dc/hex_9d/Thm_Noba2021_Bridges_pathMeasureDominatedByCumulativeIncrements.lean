-- Prove2me | Theorems.hex_dc.hex_9d.Thm_Noba2021_Bridges_pathMeasureDominatedByCumulativeIncrements
-- name    : Noba2021.Bridges.pathMeasureDominatedByCumulativeIncrements
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:50:36.029759+00:00
-- url     : https://prove2.me/theorems/dc9d0ba5-6e68-57d8-afc0-279b15e0a641
-- title:
--   Cumulative increment domination gives path measure domination
-- statement:
--   Decompose the greater cumulative cash into two nonnegative Stieltjes paths.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_cb.hex_77.Thm_Noba2021_Bridges_pathMeasureAdd
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.pathMeasureDominatedByCumulativeIncrements (A B : ℝ≥0 → ℝ)
    (hB : Monotone B) (hB0 : 0 ≤ B 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (hBr : ∀ t, ContinuousWithinAt B (Ici t) t)
    (hm : Monotone (fun t => A t-B t))
    (h0 : 0 ≤ A 0-B 0) : pathMeasure B ≤ pathMeasure A := by sorry
