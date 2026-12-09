-- Prove2me | Theorems.hex_e7.hex_5f.Thm_Noba2021_Bridges_measurableCompactPathSup
-- name    : Noba2021.Bridges.measurableCompactPathSup
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:29:40.993408+00:00
-- url     : https://prove2.me/theorems/e75f35f7-83fa-5da7-ab1e-305ddf6f8204
-- title:
--   Almost-sure measurability of compact path supremum
-- statement:
--   A right-continuous path supremum on a compact interval equals the countable rational-coordinate supremum with the endpoint included.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.measurableCompactPathSup {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hm : ∀ t, Measurable (Y t))
    (hr : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => Y s ω) (Ici t) t)
    (hb : ∀ᵐ ω ∂P, BddAbove ((fun s => |Y s ω|) '' Icc 0 T)) :
    AEStronglyMeasurable (fun ω => LevyExtrema.SBA.runSup (fun s => |Y s ω|) T) P := by sorry
