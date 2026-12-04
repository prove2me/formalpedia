-- Prove2me | Theorems.hex_f9.hex_3f.Thm_PositivityTheory_ThKEnd_Cusp_loc_neBot
-- name    : PositivityTheory.ThKEnd.Cusp.loc_neBot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:12:02.579295+00:00
-- url     : https://prove2.me/theorems/f93f5692-c0af-5dc0-8d48-0325149c9055
-- title:
--   Cusp: loc ne Bot
-- statement:
--   The Cusp construction uses the loc ne Bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LocalFieldT2Space.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LocalFieldT2Space.lean#L21-L31

import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
import Definitions.hex_89.hex_fb.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LocalFieldT2Space
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open Filter Topology GlobalTheory.WeilM Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
variable (k)

theorem PositivityTheory.ThKEnd.Cusp.loc_neBot : NeBot (𝓝[≠] (0 : k)) := by sorry
