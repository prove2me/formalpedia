-- Prove2me | Theorems.hex_fd.hex_8f.Thm_GlobalTheory_LogCris_CupModel_firstChernClass_logComponent
-- name    : GlobalTheory.LogCris.CupModel.firstChernClass_logComponent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:06:59.885782+00:00
-- url     : https://prove2.me/theorems/fd8f5a4f-a22f-500d-b6d5-6288865024c2
-- title:
--   Cup Model: first Chern Class log Component
-- statement:
--   The Cup Model construction uses the first Chern Class log Component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/FirstChernClassMemHodgeFiltration.lean#L78-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/FirstChernClassMemHodgeFiltration.lean#L78-L108

import Mathlib
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FirstChernClassMemHodgeFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory
open GlobalTheory GlobalTheory.LogCris GlobalTheory.LogCris.CupModel
variable {b : Base} {L : b.Fun}

theorem GlobalTheory.LogCris.CupModel.firstChernClass_logComponent (i : L.ι) : IsFirstChernClassOfLineBundle (LB.ofComp i : LB L) 0 := by sorry
