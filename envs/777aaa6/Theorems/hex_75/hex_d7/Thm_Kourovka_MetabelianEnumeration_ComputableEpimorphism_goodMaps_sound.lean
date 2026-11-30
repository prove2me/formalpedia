-- Prove2me | Theorems.hex_75.hex_d7.Thm_Kourovka_MetabelianEnumeration_ComputableEpimorphism_goodMaps_sound
-- name    : Kourovka.MetabelianEnumeration.ComputableEpimorphism.goodMaps_sound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T08:04:41.563327+00:00
-- url     : https://prove2.me/theorems/75d79e13-d866-4e3e-a3a4-7bbb576d953f
-- title:
--   Computable Epimorphism: good Maps sound
-- statement:
--   The Computable Epimorphism construction uses the good Maps sound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Achxy/k-17-124/blob/16624b89b2bb8c8c61f023bd153c6c60707720f3/Kourovka/Certificates/EpimorphismSemantics.lean#L52-L69
-- source:
--   https://github.com/Achxy/k-17-124/blob/16624b89b2bb8c8c61f023bd153c6c60707720f3/Kourovka/Certificates/EpimorphismSemantics.lean#L52-L69

import Definitions.hex_7d.hex_a3.Def_Kourovka_Certificates_ComputableEpimorphism
import Definitions.hex_5c.hex_ee.Def_Kourovka_Certificates_IsomorphismSemantics
import Definitions.hex_54.hex_87.Def_Kourovka_Certificates_EpimorphismSemantics
import Theorems.hex_f4.hex_15.Thm_Kourovka_MetabelianEnumeration_ComputableIsomorphism_encodeImages_length
import Theorems.hex_3a.hex_2f.Thm_Kourovka_MetabelianEnumeration_ComputableIsomorphism_encodeImages_wellFormed
import Theorems.hex_07.hex_cf.Thm_Kourovka_MetabelianEnumeration_ComputableIsomorphism_eval_substitute
import Theorems.hex_d8.hex_21.Thm_Kourovka_MetabelianEnumeration_ComputableIsomorphism_goodMaps_sound
import Theorems.hex_e6.hex_e1.Thm_Kourovka_MetabelianEnumeration_ComputableIsomorphism_interpret_encodeImages_getD
attribute [local simp] Kourovka.MetabelianEnumeration.ComputableIsomorphism.encodeImages_length
attribute [local simp] Kourovka.MetabelianEnumeration.ComputableIsomorphism.interpret_encodeImages_getD


set_option autoImplicit true
open Kourovka Kourovka.MetabelianEnumeration Kourovka.MetabelianEnumeration.ComputableEpimorphism
open NaturalWordSubstitution NaturalWordCertificates ComputablePresentations
open ComputableIsomorphism (eval_substitute encodeImages encodeImages_length
  encodeImages_wellFormed interpret_encodeImages_getD)

theorem Kourovka.MetabelianEnumeration.ComputableEpimorphism.goodMaps_sound (pq : PresentationCode × PresentationCode) (fg : Maps)
    (hv : validMaps (pq, fg)) (hg : GoodMaps pq fg) :
    ∃ F : GroupOf pq.1 →* GroupOf pq.2, Function.Surjective F := by sorry
