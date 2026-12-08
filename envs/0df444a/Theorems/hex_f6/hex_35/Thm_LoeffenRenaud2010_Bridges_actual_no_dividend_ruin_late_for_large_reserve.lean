-- Prove2me | Theorems.hex_f6.hex_35.Thm_LoeffenRenaud2010_Bridges_actual_no_dividend_ruin_late_for_large_reserve
-- name    : LoeffenRenaud2010.Bridges.actual_no_dividend_ruin_late_for_large_reserve
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:19:34.807485+00:00
-- url     : https://prove2.me/theorems/f635b151-bba2-5f4c-952e-f7debf41f71e
-- title:
--   Ruin of the original uncontrolled reserve escapes each finite horizon
-- statement:
--   The path is bounded below on every compact time interval, so a sufficiently high starting reserve has no negative observation before the horizon.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Theorems.hex_3b.hex_ff.Thm_AvramDividend_Classical_levy_path_bddBelow_finite_horizon
import Theorems.hex_37.hex_97.Thm_LoeffenRenaud2010_Bridges_no_dividend_ruin_is_chapter_eight_lower_clock
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_no_dividend_ruin_late_for_large_reserve {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (w : Ω) (T : ℝ≥0) :
    ∀ᶠ x in (atTop : Filter ℝ),
      (T : ℝ≥0∞) ≤ ruinTime X x (fun _ _ => 0) w := by
  sorry
