-- Prove2me | Theorems.hex_e0.hex_fd.Thm_LateralTheory_E_E4_goal_of
-- name    : LateralTheory.E.E4.goal_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:19:51.299538+00:00
-- url     : https://prove2.me/theorems/e0fd9892-9ec0-56d7-80f9-3ab9093f82c7
-- title:
--   E4: goal of
-- statement:
--   The E4 construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H0TwistOverClosedField.lean#L114-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/H0TwistOverClosedField.lean#L114-L176

import Definitions.hex_bd.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterEFour
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.E4

theorem LateralTheory.E.E4.goal_of (hH0 : H0TwistOverClosedField) (hPt : LeafPt) (hComp : LeafComp) (hDesc : LeafDesc) (hSS : LeafSS) (hU : LeafUnits)
    (hPic : LeafPic) (hKum : LeafKum) (hCurve : LeafCurve) (hKill : LeafKill) (hGeo : LeafGeo) (hSpec : LeafSpec)
    (hGhost : LeafGhost) : LateralTheory.E.EtaleChapterEFour := by sorry
