-- Prove2me | Theorems.hex_f4.hex_a6.Thm_PositivityTheory_ThKF0_evZero_of_adapted
-- name    : PositivityTheory.ThKF0.evZero_of_adapted
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:02:35.240861+00:00
-- url     : https://prove2.me/theorems/f4a64a2c-fd0c-50cb-9a00-457d1f10db01
-- title:
--   Th KF0: ev Zero of adapted
-- statement:
--   The Th KF0 construction uses the ev Zero of adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvCone.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvCone.lean#L7-L8

import Definitions.hex_cb.hex_d4.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvAdel
import Definitions.hex_87.hex_3a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_SchwartzDq
import Definitions.hex_2b.hex_b0.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdelicEstimatesHolds
import Definitions.hex_f0.hex_fd.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem PositivityTheory.ThKF0.evZero_of_adapted (h : PositivityTheory.ThKF0.AdaptedModelEvaluationAtZero) : GlobalTheory.ThK.EvZero := by sorry
