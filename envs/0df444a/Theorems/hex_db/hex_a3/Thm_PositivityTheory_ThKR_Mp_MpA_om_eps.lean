-- Prove2me | Theorems.hex_db.hex_a3.Thm_PositivityTheory_ThKR_Mp_MpA_om_eps
-- name    : PositivityTheory.ThKR.Mp.MpA.om_eps
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T12:30:55.731894+00:00
-- url     : https://prove2.me/theorems/dba3ad86-64d0-4f1c-ac13-fa6c1fddad48
-- title:
--   Mp A: om eps
-- statement:
--   The Mp A construction uses the om eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/MetaplecticDerivatives/ContinuousTo.lean#L93-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/MetaplecticDerivatives/ContinuousTo.lean#L93-L93

import Definitions.hex_39.hex_8f.Def_Development_WeilBound_ThetaLifts_Reductions_MetaplecticDerivatives_ContinuousPair
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_ThetaLifts_Reductions_MetaplecticDerivatives_ContinuousTo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex SchwartzMap Matrix GlobalTheory.RealWeil PositivityTheory.ThKF.E Filter Topology PositivityTheory.ThKR.LL LineDeriv
open scoped Real ContDiff
open PositivityTheory PositivityTheory.ThKR PositivityTheory.ThKR.Mp
variable {l : Type} [Fintype l] [DecidableEq l]
open PositivityTheory.ThKR.Mp.MpA

theorem PositivityTheory.ThKR.Mp.MpA.om_eps (f : L2 l) : om (eps : G l) f = -f := by sorry
