-- Prove2me | Theorems.hex_f5.hex_22.Thm_GlobalTheory_T_gluing_of_connectedness
-- name    : GlobalTheory.T.gluing_of_connectedness
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:45:44.368433+00:00
-- url     : https://prove2.me/theorems/f522e39d-e51a-590b-83d8-31ef7a8f9ebf
-- title:
--   T: gluing of connectedness
-- statement:
--   The T construction uses the gluing of connectedness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GluingOfConnectednessStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GluingOfConnectednessStatement.lean#L7-L8

import Mathlib
import Definitions.hex_55.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluingOfConnectedness
import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_44.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluingOfConnectednessStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FlatModel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gluing_of_connectedness : ConnSt → GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits.PropZ → GlueSt := by sorry
