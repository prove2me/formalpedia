-- Prove2me | Theorems.hex_e8.hex_4f.Thm_QEC_Coding_BDL26OwnerIncidenceMasks_actualHistory_length
-- name    : QEC.Coding.BDL26OwnerIncidenceMasks.actualHistory_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T09:16:56.996302+00:00
-- url     : https://prove2.me/theorems/e84f1441-e8e3-4801-8bd7-3f425c5b00fb
-- title:
--   BDL26 Owner Incidence Masks: actual History length
-- statement:
--   The BDL26 Owner Incidence Masks construction uses the actual History length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/History.lean#L81-L85
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/History.lean#L81-L85

import Definitions.hex_24.hex_72.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter
import Definitions.hex_a1.hex_ee.Def_QEC_Coding_FiniteAlternatingConstruction_RZDecoderAdapter
import Definitions.hex_93.hex_4b.Def_QEC_Coding_FourDimensionalToricCode_Decoder_LevelTwoHistory
import Definitions.hex_d7.hex_66.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_History
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26OwnerIncidenceMasks
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open MultiscaleDecoder
open scoped Classical

theorem QEC.Coding.BDL26OwnerIncidenceMasks.actualHistory_length (S : OddScale) (n : Nat)
    (sigma : (indexedFamily S (n + 2)).Syndrome (TopIndex (n + 2))) :
    (actualHistory S n sigma).length = n + 1 := by sorry
