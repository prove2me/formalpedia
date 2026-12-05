-- Prove2me | Theorems.hex_f2.hex_38.Thm_GlobalTheory_SURankOneSeries_hasSum_series
-- name    : GlobalTheory.SURankOneSeries.hasSum_series
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:45:03.255182+00:00
-- url     : https://prove2.me/theorems/f23869c3-2f7b-57c3-a1ea-0137f51e3ce7
-- title:
--   SURank One Series: has Sum series
-- statement:
--   The SURank One Series construction uses the has Sum series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasSumSu21RankOneSeriesDifferences.lean#L50-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasSumSu21RankOneSeriesDifferences.lean#L50-L85

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_63.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumSu21RankOneSeriesDifferences
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
open GlobalTheory GlobalTheory.SURankOneSeries

theorem GlobalTheory.SURankOneSeries.hasSum_series : ∀ (q : ℕ), 2 ≤ q → ∀ z : ℂ, ‖z‖ < 1 →
    HasSum (fun j : ℕ => (z / (q : ℂ) ^ 2) ^ j *
      ((q : ℂ) ^ (j + 2 * (j / 2)) - (if j = 0 then 0 else (q : ℂ) ^ (j - 1 + 2 * ((j - 1) / 2))))) (cSU q z) := by sorry
