-- Prove2me | Theorems.hex_e8.hex_34.Thm_UpperTheory_TNZ_step_spLat
-- name    : UpperTheory.TNZ.step_spLat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T10:50:00.990478+00:00
-- url     : https://prove2.me/theorems/e834e535-2607-5be8-ba56-45e5ae5dd0e9
-- title:
--   TNZ: step sp Lat
-- statement:
--   The TNZ construction uses the step sp Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpLat.lean#L97-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/PSpLat.lean#L97-L139

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_0b.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.SmGL
open UpperTheory UpperTheory.TNZ
open P_spLat

theorem UpperTheory.TNZ.step_spLat : SpecialLatticeProp := by sorry
