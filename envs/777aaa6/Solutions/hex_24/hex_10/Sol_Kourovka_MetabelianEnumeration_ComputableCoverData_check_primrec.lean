-- Prove2me | solution 1 for Kourovka.MetabelianEnumeration.ComputableCoverData.check_primrec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T08:13:39.493646+00:00
-- url     : https://prove2.me/submissions/617e5cf4-c324-465f-96c6-b4f6bf29b1e6

import Definitions.hex_9f.hex_78.Def_Kourovka_Polyhedral_ComputableCone
import Definitions.hex_40.hex_b0.Def_Kourovka_Covers_CertifiedCover
import Definitions.hex_4f.hex_0c.Def_Kourovka_Covers_ComputableCoverData
import Theorems.hex_d2.hex_64.Thm_Kourovka_MetabelianEnumeration_ComputableCoverData_dimension_primrec
import Theorems.hex_ea.hex_bd.Thm_Kourovka_MetabelianEnumeration_ComputableCoverData_supports_primrec
import Theorems.hex_67.hex_18.Thm_Kourovka_MetabelianEnumeration_ComputableCone_checkMargin_primrec


set_option autoImplicit true
open Kourovka Kourovka.MetabelianEnumeration Kourovka.MetabelianEnumeration.ComputableCoverData
open ComputableIntegers FiniteCover
namespace Kourovka.MetabelianEnumeration.ComputableCoverData
theorem _root_.solution : Primrec₂ check :=
  ComputableCone.checkMargin_primrec.comp ((dimension_primrec.comp Primrec.fst).pair Primrec.snd)
    (supports_primrec.comp Primrec.fst)
end Kourovka.MetabelianEnumeration.ComputableCoverData
