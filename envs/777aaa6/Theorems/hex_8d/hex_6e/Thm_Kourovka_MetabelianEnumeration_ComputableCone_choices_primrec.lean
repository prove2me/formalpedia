-- Prove2me | Theorems.hex_8d.hex_6e.Thm_Kourovka_MetabelianEnumeration_ComputableCone_choices_primrec
-- name    : Kourovka.MetabelianEnumeration.ComputableCone.choices_primrec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T07:53:32.372183+00:00
-- url     : https://prove2.me/theorems/8d6e2d1e-a95f-4722-9ee5-a7b6b4efa82e
-- title:
--   Computable Cone: choices primrec
-- statement:
--   The Computable Cone construction uses the choices primrec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Achxy/k-17-124/blob/16624b89b2bb8c8c61f023bd153c6c60707720f3/Kourovka/Polyhedral/ComputableCone.lean#L249-L258
-- source:
--   https://github.com/Achxy/k-17-124/blob/16624b89b2bb8c8c61f023bd153c6c60707720f3/Kourovka/Polyhedral/ComputableCone.lean#L249-L258

import Definitions.hex_60.hex_8b.Def_Kourovka_Polyhedral_ComputableFourierMotzkin
import Definitions.hex_f6.hex_6b.Def_Kourovka_Polyhedral_ConeVerifier
import Definitions.hex_9f.hex_78.Def_Kourovka_Polyhedral_ComputableCone
set_option autoImplicit true
open Kourovka Kourovka.MetabelianEnumeration Kourovka.MetabelianEnumeration.ComputableCone
open ComputableIntegers
open ComputableFourierMotzkin (RowCode decodeRow)

theorem Kourovka.MetabelianEnumeration.ComputableCone.choices_primrec : Primrec₂ choices := by sorry
