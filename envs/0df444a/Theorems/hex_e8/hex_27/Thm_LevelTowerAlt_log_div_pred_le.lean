-- Prove2me | Theorems.hex_e8.hex_27.Thm_LevelTowerAlt_log_div_pred_le
-- name    : LevelTowerAlt.log_div_pred_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:20:04.678549+00:00
-- url     : https://prove2.me/theorems/e827d00f-2415-4371-bf2c-e7e4271fde08
-- title:
--   Level Tower Alt: log div pred le
-- statement:
--   The Level Tower Alt construction uses the log div pred le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/SumLogPrimeRatioLe.lean#L7-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/SumLogPrimeRatioLe.lean#L7-L26

import Definitions.hex_93.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumPrimeLogDivPredLeLogAdd
import Definitions.hex_de.hex_f9.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SumLogPrimeRatioLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open LevelTowerAlt

theorem LevelTowerAlt.log_div_pred_le (p B : ℕ) (hB : 2 ≤ B) (h : B < p) :
    Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ 3 * Real.log B / B := by sorry
