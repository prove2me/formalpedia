-- Prove2me | Theorems.hex_e3.hex_50.Thm_GroundTheory_PAdicHodge_WittTilt_tildeFrob_wittFpbarToTilde
-- name    : GroundTheory.PAdicHodge.WittTilt.tildeFrob_wittFpbarToTilde
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:04:02.223709+00:00
-- url     : https://prove2.me/theorems/e3508e11-3c28-50cf-b465-749f486870fb
-- title:
--   Witt Tilt: tilde Frob witt Fpbar To Tilde
-- statement:
--   The Witt Tilt construction uses the tilde Frob witt Fpbar To Tilde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WACommon.lean#L406-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WACommon.lean#L406-L410

import Mathlib
import Definitions.hex_ff.hex_5f.Def_GroundTheory_PAdicHodge_BCrisNewtonLift
import Definitions.hex_cd.hex_c4.Def_GroundTheory_PAdicHodge_PhiGammaBase
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_a6.hex_85.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialUnits
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittTilt
open _root_.WittVector
open PhiGamma EigenWitt
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "W̄" => WittVector p (Fpbar p)

theorem GroundTheory.PAdicHodge.WittTilt.tildeFrob_wittFpbarToTilde (x : WFrac p) :
    (frob ℂ_[p] p).tildeFrob (wittFpbarToTilde p x) = wittFpbarToTilde p (frobFrac p x) := by sorry
