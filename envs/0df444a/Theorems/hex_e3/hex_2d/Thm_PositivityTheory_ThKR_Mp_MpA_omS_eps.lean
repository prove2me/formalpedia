-- Prove2me | Theorems.hex_e3.hex_2d.Thm_PositivityTheory_ThKR_Mp_MpA_omS_eps
-- name    : PositivityTheory.ThKR.Mp.MpA.omS_eps
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T12:30:07.314818+00:00
-- url     : https://prove2.me/theorems/e32d7609-169e-41cd-937c-8f57812cca57
-- title:
--   Mp A: om S eps
-- statement:
--   The Mp A construction uses the om S eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/MetaplecticDerivatives/ContinuousTo.lean#L95-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/MetaplecticDerivatives/ContinuousTo.lean#L95-L97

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

theorem PositivityTheory.ThKR.Mp.MpA.omS_eps (f : Sch l) : omS (eps : G l) f = -f := by sorry
