-- Prove2me | Theorems.hex_f6.hex_ad.Thm_PositivityTheory_HtPt_Narrow_zarhin
-- name    : PositivityTheory.HtPt.Narrow.zarhin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:47:47.391295+00:00
-- url     : https://prove2.me/theorems/f6ad3fe3-fb15-56d1-adba-1b173ae1d080
-- title:
--   Narrow: zarhin
-- statement:
--   The Narrow construction uses the zarhin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ZarTop.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ZarTop.lean#L6-L7

import Definitions.hex_62.hex_cb.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_ZarhinStatementOfDualCubeQiR
import Definitions.hex_f7.hex_6f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_CubeTheorem_CubeTheoremHolds
import Definitions.hex_28.hex_be.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ZarTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Narrow

theorem PositivityTheory.HtPt.Narrow.zarhin (hD : GlobalTheory.Published.DualAbelianScheme) : GlobalTheory.CompanionTheory.Ar.GR.ZarhinStatement := by sorry
