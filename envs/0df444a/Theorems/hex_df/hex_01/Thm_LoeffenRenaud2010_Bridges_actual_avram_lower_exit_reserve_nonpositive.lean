-- Prove2me | Theorems.hex_df.hex_01.Thm_LoeffenRenaud2010_Bridges_actual_avram_lower_exit_reserve_nonpositive
-- name    : LoeffenRenaud2010.Bridges.actual_avram_lower_exit_reserve_nonpositive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T08:52:52.570397+00:00
-- url     : https://prove2.me/theorems/df01daec-1dbc-5e32-9208-45346a559db7
-- title:
--   The stopped uncontrolled reserve is nonpositive at finite lower exit
-- statement:
--   Use right continuity at the strict lower passage clock, allowing equality on continuous crossing.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Theorems.hex_65.hex_d0.Thm_LoeffenRenaud2010_Bridges_lower_exit_terminal_nonpositive
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_avram_lower_exit_reserve_nonpositive {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (w : Ω) (t : ℝ≥0)
    (ht : Kyprianou.Ch08.tauMinus X.X (-x) w = (t : ℝ≥0∞)) :
    x + X.X t w ≤ 0 := by
  sorry
