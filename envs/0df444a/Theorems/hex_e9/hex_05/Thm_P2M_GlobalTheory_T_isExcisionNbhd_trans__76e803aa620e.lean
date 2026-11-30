-- Prove2me | Theorems.hex_e9.hex_05.Thm_P2M_GlobalTheory_T_isExcisionNbhd_trans__76e803aa620e
-- name    : P2M_GlobalTheory_T_isExcisionNbhd_trans__76e803aa620e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:30:10.399685+00:00
-- url     : https://prove2.me/theorems/e905a588-1e37-5a8a-ae64-abe36a23d1cb
-- title:
--   P2 M Global Theory T is Excision Nbhd trans  76e803aa620e: P2 M Global Theory T is Excision Nbhd trans  76e803aa620e
-- statement:
--   The P2 M Global Theory T is Excision Nbhd trans  76e803aa620e construction uses the P2 M Global Theory T is Excision Nbhd trans  76e803aa620e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExcisionNbhdTransStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExcisionNbhdTransStatement.lean#L6-L7

import Mathlib
import Definitions.hex_cb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdTrans
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdTransStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isExcisionNbhd_trans__76e803aa620e : ∀ (A A' A'' : Type) [CommRing A] [CommRing A'] [CommRing A''] [Algebra A A'] [Algebra A' A''] [Algebra A A''] [IsScalarTower A A' A''] (h : A), IsExcisionNbhd A A' h → IsExcisionNbhd A' A'' (algebraMap A A' h) → IsExcisionNbhd A A'' h := by sorry

alias «GlobalTheory».«T».«isExcisionNbhd_trans'» := P2M_GlobalTheory_T_isExcisionNbhd_trans__76e803aa620e
