-- Prove2me | solution 1 for Kourovka.MetabelianEnumeration.ComputableEpimorphism.good_obligations
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T08:04:38.208927+00:00
-- url     : https://prove2.me/submissions/b9f5f2ac-07b1-4fe5-9225-0ce703b34fb5

import Definitions.hex_7d.hex_a3.Def_Kourovka_Certificates_ComputableEpimorphism
import Definitions.hex_5c.hex_ee.Def_Kourovka_Certificates_IsomorphismSemantics
import Definitions.hex_54.hex_87.Def_Kourovka_Certificates_EpimorphismSemantics
import Theorems.hex_f4.hex_15.Thm_Kourovka_MetabelianEnumeration_ComputableIsomorphism_encodeImages_length
import Theorems.hex_3a.hex_2f.Thm_Kourovka_MetabelianEnumeration_ComputableIsomorphism_encodeImages_wellFormed
import Theorems.hex_07.hex_cf.Thm_Kourovka_MetabelianEnumeration_ComputableIsomorphism_eval_substitute
import Theorems.hex_e6.hex_e1.Thm_Kourovka_MetabelianEnumeration_ComputableIsomorphism_interpret_encodeImages_getD
attribute [local simp] Kourovka.MetabelianEnumeration.ComputableIsomorphism.encodeImages_length
attribute [local simp] Kourovka.MetabelianEnumeration.ComputableIsomorphism.interpret_encodeImages_getD



set_option autoImplicit true
open Kourovka Kourovka.MetabelianEnumeration Kourovka.MetabelianEnumeration.ComputableEpimorphism
open NaturalWordSubstitution NaturalWordCertificates ComputablePresentations
open ComputableIsomorphism (eval_substitute encodeImages encodeImages_length
  encodeImages_wellFormed interpret_encodeImages_getD)
namespace Kourovka.MetabelianEnumeration.ComputableEpimorphism
theorem _root_.solution (pq : PresentationCode × PresentationCode) (fg : Maps) :
    (∀ input ∈ obligations (pq, fg), Good input) ↔ GoodMaps pq fg := by
  simp only [obligations, List.forall_mem_append, ComputableIsomorphism.relatorChecks,
    ComputableIsomorphism.inverseChecks, List.forall_mem_map, List.mem_range, GoodMaps]
end Kourovka.MetabelianEnumeration.ComputableEpimorphism
