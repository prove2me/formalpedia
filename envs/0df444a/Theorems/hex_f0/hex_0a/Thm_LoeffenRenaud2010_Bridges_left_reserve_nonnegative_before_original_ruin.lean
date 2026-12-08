-- Prove2me | Theorems.hex_f0.hex_0a.Thm_LoeffenRenaud2010_Bridges_left_reserve_nonnegative_before_original_ruin
-- name    : LoeffenRenaud2010.Bridges.left_reserve_nonnegative_before_original_ruin
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T07:20:19.892011+00:00
-- url     : https://prove2.me/theorems/f00a8d56-080e-506b-aec4-f670804a4638
-- title:
--   The actual controlled reserve has a nonnegative left limit at ruin
-- statement:
--   The reserve is nonnegative strictly before its first negative time; taking the left limit at or before ruin preserves this bound. This gives the pathwise jump-size domination for Lemma 3.1.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.MonotoneConvergence

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.left_reserve_nonnegative_before_original_ruin {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (w : Ω) (t : ℝ≥0) (v : ℝ)
    (ht : 0 < t)
    (hlim : Tendsto (fun u => riskProcess X x D u w) (𝓝[<] t) (𝓝 v))
    (hbefore : (t : ℝ≥0∞) ≤ ruinTime X x D w) : 0 ≤ v := by
  sorry
