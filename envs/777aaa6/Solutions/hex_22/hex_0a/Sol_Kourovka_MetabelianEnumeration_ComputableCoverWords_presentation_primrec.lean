-- Prove2me | solution 1 for Kourovka.MetabelianEnumeration.ComputableCoverWords.presentation_primrec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T08:19:00.602304+00:00
-- url     : https://prove2.me/submissions/ec33d13f-1797-44ae-ba4f-a486cac9e856

import Definitions.hex_3b.hex_e9.Def_Kourovka_Covers_ComputableLatticeBall
import Definitions.hex_00.hex_1d.Def_Kourovka_Presentations_RelatorCodes
import Definitions.hex_93.hex_32.Def_Kourovka_Covers_ComputableCoverWords
import Theorems.hex_c4.hex_03.Thm_Kourovka_MetabelianEnumeration_ComputableCoverWords_relators_primrec
import Theorems.hex_54.hex_a3.Thm_Kourovka_MetabelianEnumeration_ComputableCoverData_alphabet_primrec
import Theorems.hex_d2.hex_64.Thm_Kourovka_MetabelianEnumeration_ComputableCoverData_dimension_primrec
import Theorems.hex_45.hex_28.Thm_Kourovka_MetabelianEnumeration_ComputableWords_toWord_primrec


set_option autoImplicit true
open Kourovka Kourovka.MetabelianEnumeration Kourovka.MetabelianEnumeration.ComputableCoverWords
open ComputableCoverData
namespace Kourovka.MetabelianEnumeration.ComputableCoverWords
theorem _root_.solution : Primrec₂ presentation :=
  (Primrec.nat_add.comp (dimension_primrec.comp Primrec.fst) (alphabet_primrec.comp Primrec.fst)).pair
    (Primrec.list_map relators_primrec (ComputableWords.toWord_primrec.comp Primrec.snd).to₂)
end Kourovka.MetabelianEnumeration.ComputableCoverWords
