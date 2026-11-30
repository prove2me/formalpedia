-- Prove2me | Theorems.hex_f9.hex_66.Thm_GlobalTheory_VertUnits_divConstClosedPts_of_divConstOrigin
-- name    : GlobalTheory.VertUnits.divConstClosedPts_of_divConstOrigin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:55.413915+00:00
-- url     : https://prove2.me/theorems/f9666d8f-5e17-5414-8784-fc8b4f45c0fc
-- title:
--   Vert Units: div Const Closed Pts of div Const Origin
-- statement:
--   The Vert Units construction uses the div Const Closed Pts of div Const Origin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorsOfConstantsClosedPointsOfOrigin.lean#L8-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorsOfConstantsClosedPointsOfOrigin.lean#L8-L96

import Mathlib
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstClosedPts
import Definitions.hex_29.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorTrivialClosedPointsOfOriginClosedFibre
import Definitions.hex_d5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorsOfConstantsClosedPointsOfOrigin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.VertUnits

theorem GlobalTheory.VertUnits.divConstClosedPts_of_divConstOrigin :
    GlobalTheory.VertUnits.DivConstOrigin → GlobalTheory.VertUnits.DivConstClosedPts := by sorry
