-- Prove2me | Theorems.hex_fe.hex_cc.Thm_GlobalTheory_HTW_Model_WC_isGreatest
-- name    : GlobalTheory.HTW.Model.WC_isGreatest
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:18:06.784017+00:00
-- url     : https://prove2.me/theorems/feccb674-b74b-513e-8cc6-c8692095c70f
-- title:
--   Model: WC is Greatest
-- statement:
--   The Model construction uses the WC is Greatest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardTargetJumpsEqRank.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CardTargetJumpsEqRank.lean#L43-L44

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardTargetJumpsEqRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.Model

theorem GlobalTheory.HTW.Model.WC_isGreatest : IsGreatest (Set.range WC.sz) 500 := by sorry
