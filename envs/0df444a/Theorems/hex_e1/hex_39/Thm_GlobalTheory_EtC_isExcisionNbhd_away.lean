-- Prove2me | Theorems.hex_e1.hex_39.Thm_GlobalTheory_EtC_isExcisionNbhd_away
-- name    : GlobalTheory.EtC.isExcisionNbhd_away
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:17:32.215738+00:00
-- url     : https://prove2.me/theorems/e139222d-ef5d-5352-9125-9e62bfc6d22a
-- title:
--   Et C: is Excision Nbhd away
-- statement:
--   The Et C construction uses the is Excision Nbhd away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExcisionNbhdAway.lean#L6-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExcisionNbhdAway.lean#L6-L70

import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_f7.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.isExcisionNbhd_away : ∀ (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A'] (h : A),
    IsExcisionNbhd A A' h → ∀ a b : A', a * b - 1 ∈ Ideal.span {algebraMap A A' h} →
      IsExcisionNbhd A (Localization.Away a) h := by sorry
