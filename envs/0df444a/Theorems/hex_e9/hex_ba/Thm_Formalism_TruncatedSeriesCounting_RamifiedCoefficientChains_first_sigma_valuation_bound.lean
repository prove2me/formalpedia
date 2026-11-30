-- Prove2me | Theorems.hex_e9.hex_ba.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_first_sigma_valuation_bound
-- name    : Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.first_sigma_valuation_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:50:01.266261+00:00
-- url     : https://prove2.me/theorems/e9ba2020-0cfb-46ed-a5bc-25910ca7efb1
-- title:
--   Ramified Coefficient Chains: first sigma valuation bound
-- statement:
--   The Ramified Coefficient Chains construction uses the first sigma valuation bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/FirstSigmaValuationBound.lean#L54-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/FirstSigmaValuationBound.lean#L54-L203

import Definitions.hex_c5.hex_bb.Def_Formalism_TruncatedSeriesCounting_RamifiedValuationInequality
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_1d.hex_9a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_FirstSigmaValuationBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains
open Finset

theorem Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.first_sigma_valuation_bound : TwoIntervalValuationSumBound := by sorry
