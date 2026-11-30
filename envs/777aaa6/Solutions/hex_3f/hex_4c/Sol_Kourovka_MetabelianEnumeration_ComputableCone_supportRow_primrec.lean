-- Prove2me | solution 1 for Kourovka.MetabelianEnumeration.ComputableCone.supportRow_primrec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T08:05:59.308081+00:00
-- url     : https://prove2.me/submissions/04c0ff57-f034-402f-9580-70d24ee931a6

import Definitions.hex_60.hex_8b.Def_Kourovka_Polyhedral_ComputableFourierMotzkin
import Definitions.hex_f6.hex_6b.Def_Kourovka_Polyhedral_ConeVerifier
import Definitions.hex_9f.hex_78.Def_Kourovka_Polyhedral_ComputableCone
import Theorems.hex_ac.hex_6e.Thm_Kourovka_MetabelianEnumeration_ComputableCone_powTwo_primrec
import Theorems.hex_ef.hex_d8.Thm_Kourovka_MetabelianEnumeration_ComputableIntegers_mul_primrec
import Theorems.hex_98.hex_66.Thm_Kourovka_MetabelianEnumeration_ComputableWords_mul_primrec


set_option autoImplicit true
open Kourovka Kourovka.MetabelianEnumeration Kourovka.MetabelianEnumeration.ComputableCone
open ComputableIntegers
open ComputableFourierMotzkin (RowCode decodeRow)
namespace Kourovka.MetabelianEnumeration.ComputableCone
theorem _root_.solution : Primrec₂ supportRow :=
  (Primrec.list_map Primrec.snd
    (mul_primrec.comp (powTwo_primrec.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂).pair
    (Primrec.const (-1))
end Kourovka.MetabelianEnumeration.ComputableCone
