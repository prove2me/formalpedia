-- Prove2me | Theorems.hex_c2.hex_a1.Thm_Kourovka_MetabelianEnumeration_EpimorphismEnumeration_source_primrec
-- name    : Kourovka.MetabelianEnumeration.EpimorphismEnumeration.source_primrec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T08:26:44.178218+00:00
-- url     : https://prove2.me/theorems/c2a10c43-2edd-412c-9c5e-e83ea633e6e7
-- title:
--   Epimorphism Enumeration: source primrec
-- statement:
--   The source presentation can be constructed primitive recursively.
--
--   Source: https://github.com/Achxy/k-17-124/blob/16624b89b2bb8c8c61f023bd153c6c60707720f3/Kourovka/Enumeration/EpimorphismEnumeration.lean#L42-L45
-- source:
--   https://github.com/Achxy/k-17-124/blob/16624b89b2bb8c8c61f023bd153c6c60707720f3/Kourovka/Enumeration/EpimorphismEnumeration.lean#L42-L45

import Definitions.hex_54.hex_87.Def_Kourovka_Certificates_EpimorphismSemantics
import Definitions.hex_5e.hex_c8.Def_Kourovka_Enumeration_EnumerationCofinality
import Definitions.hex_ae.hex_05.Def_Kourovka_Covers_ComputableCoverSemantics
import Definitions.hex_15.hex_ed.Def_Kourovka_Covers_ComputableCoverBounds
import Definitions.hex_cd.hex_b8.Def_Kourovka_Enumeration_EpimorphismEnumeration
import Theorems.hex_35.hex_ef.Thm_Kourovka_MetabelianEnumeration_ComputableEnumeration_source_primrec

set_option autoImplicit true
set_option autoImplicit false
open Kourovka Kourovka.MetabelianEnumeration Kourovka.MetabelianEnumeration.EpimorphismEnumeration

theorem Kourovka.MetabelianEnumeration.EpimorphismEnumeration.source_primrec : Primrec source := by sorry
