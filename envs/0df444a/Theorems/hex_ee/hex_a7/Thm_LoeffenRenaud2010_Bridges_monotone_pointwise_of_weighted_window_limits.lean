-- Prove2me | Theorems.hex_ee.hex_a7.Thm_LoeffenRenaud2010_Bridges_monotone_pointwise_of_weighted_window_limits
-- name    : LoeffenRenaud2010.Bridges.monotone_pointwise_of_weighted_window_limits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:55:45.992881+00:00
-- url     : https://prove2.me/theorems/eea7758e-7aa9-5225-ab43-b0c021650a62
-- title:
--   Weighted window convergence identifies a monotone sequence pointwise
-- statement:
--   Squeeze each evaluation between two local weighted averages, and shrink the windows using continuity of the limit.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Pseudo.Basic

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.monotone_pointwise_of_weighted_window_limits (F : ℕ → ℝ → ℝ) (W w : ℝ → ℝ)
    (hC : ContinuousOn W (Ioi 0)) (hw : ContinuousOn w (Ioi 0))
    (hwP : ∀ x > 0, 0 < w x)
    (hFC : ∀ n, ContinuousOn (F n) (Ioi 0))
    (hMono : ∀ n, MonotoneOn (F n) (Ioi 0))
    (hI : ∀ a b, 0 < a → a < b →
      Tendsto (fun n => ∫ y in a..b, w y*F n y) atTop (𝓝 (∫ y in a..b, w y*W y))) :
    ∀ x > 0, Tendsto (fun n => F n x) atTop (𝓝 (W x)) := by
  sorry
