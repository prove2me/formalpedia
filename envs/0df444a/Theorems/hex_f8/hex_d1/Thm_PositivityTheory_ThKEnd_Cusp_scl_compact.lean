-- Prove2me | Theorems.hex_f8.hex_d1.Thm_PositivityTheory_ThKEnd_Cusp_scl_compact
-- name    : PositivityTheory.ThKEnd.Cusp.scl_compact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:55:17.138156+00:00
-- url     : https://prove2.me/theorems/f8d15c10-4730-5a89-a588-0e15a60b95fd
-- title:
--   Cusp: scl compact
-- statement:
--   The Cusp construction uses the scl compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ZariskiLocallyAffineLine.lean#L91-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ZariskiLocallyAffineLine.lean#L91-L96

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open Filter Topology GlobalTheory.WeilM
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
variable {k : Type} [Field k] [TopologicalSpace k] [Module k V] [ContinuousSMul k V]

theorem PositivityTheory.ThKEnd.Cusp.scl_compact {Λ : AddSubgroup V} (hc : IsCompact (Λ : Set V)) {a : k} (ha : a ≠ 0) : IsCompact (scl a Λ : Set V) := by sorry
