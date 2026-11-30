-- Prove2me | solution 1 for Kourovka.MetabelianEnumeration.ComputablePresentations.checkTrivial_primrec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T08:03:40.668416+00:00
-- url     : https://prove2.me/submissions/6b5483e7-a51c-4047-bc67-f4c311e269c1

import Definitions.hex_ae.hex_0a.Def_Kourovka_Computability_ComputableClosure
import Definitions.hex_fe.hex_ba.Def_Kourovka_Computability_ComputablePresentations
import Theorems.hex_84.hex_40.Thm_Kourovka_MetabelianEnumeration_ComputablePresentations_naturalRelators_primrec
import Theorems.hex_93.hex_70.Thm_Kourovka_MetabelianEnumeration_ComputablePresentations_validInput_primrec
import Theorems.hex_af.hex_c1.Thm_Kourovka_MetabelianEnumeration_ComputableClosure_checkNat_primrec
import Theorems.hex_4a.hex_4a.Thm_Kourovka_MetabelianEnumeration_ComputableWords_inv_primrec
import Theorems.hex_3d.hex_8b.Thm_Kourovka_MetabelianEnumeration_ComputableWords_mk_primrec
import Theorems.hex_98.hex_66.Thm_Kourovka_MetabelianEnumeration_ComputableWords_mul_primrec


set_option autoImplicit true
open Kourovka Kourovka.MetabelianEnumeration Kourovka.MetabelianEnumeration.ComputablePresentations
open ComputableWords
namespace Kourovka.MetabelianEnumeration.ComputablePresentations
theorem _root_.solution : Primrec₂ checkTrivial :=
  Primrec.and.comp (validInput_primrec.decide.comp Primrec.fst)
    ((ComputableClosure.checkNat_primrec mul_primrec inv_primrec).comp
      (((naturalRelators_primrec.comp Primrec.fst).pair (mk_primrec.comp Primrec.snd)).comp
        Primrec.fst) Primrec.snd)
end Kourovka.MetabelianEnumeration.ComputablePresentations
