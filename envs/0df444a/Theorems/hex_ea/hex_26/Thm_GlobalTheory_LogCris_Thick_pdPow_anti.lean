-- Prove2me | Theorems.hex_ea.hex_26.Thm_GlobalTheory_LogCris_Thick_pdPow_anti
-- name    : GlobalTheory.LogCris.Thick.pdPow_anti
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:44:55.668753+00:00
-- url     : https://prove2.me/theorems/ea262334-4912-538d-b241-ee764c575dbc
-- title:
--   Thick: pd Pow anti
-- statement:
--   The Thick construction uses the pd Pow anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsDPMorphismBot.lean#L183-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsDPMorphismBot.lean#L183-L184

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsDPMorphismBot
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
open CategoryTheory DividedPowers
open GlobalTheory GlobalTheory.LogCris
attribute [instance] Base.ring
attribute [instance] LogFun.fin
variable {b : Base} (L : b.Fun)
attribute [instance] Thick.ring
open GlobalTheory.LogCris.Thick
variable {L}

theorem GlobalTheory.LogCris.Thick.pdPow_anti (T : Thick L) {r r' : ℕ} (h : r ≤ r') : T.pdPow r' ≤ T.pdPow r := by sorry
