-- Prove2me | Theorems.hex_d6.hex_cd.Thm_Kourovka_MetabelianEnumeration_ComputableFourierMotzkin_combine_coeff
-- name    : Kourovka.MetabelianEnumeration.ComputableFourierMotzkin.combine_coeff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T07:52:24.911437+00:00
-- url     : https://prove2.me/theorems/d6cd8745-b731-4b68-8e0a-5a9981c8ce81
-- title:
--   Computable Fourier Motzkin: combine coeff
-- statement:
--   The Computable Fourier Motzkin construction uses the combine coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Achxy/k-17-124/blob/16624b89b2bb8c8c61f023bd153c6c60707720f3/Kourovka/Polyhedral/ComputableFourierMotzkin.lean#L99-L106
-- source:
--   https://github.com/Achxy/k-17-124/blob/16624b89b2bb8c8c61f023bd153c6c60707720f3/Kourovka/Polyhedral/ComputableFourierMotzkin.lean#L99-L106

import Definitions.hex_9b.hex_16.Def_Kourovka_Computability_ComputableIntegers
import Definitions.hex_aa.hex_a1.Def_Kourovka_Polyhedral_FourierMotzkin
import Definitions.hex_60.hex_8b.Def_Kourovka_Polyhedral_ComputableFourierMotzkin
set_option autoImplicit true
open Kourovka Kourovka.MetabelianEnumeration Kourovka.MetabelianEnumeration.ComputableFourierMotzkin
open ComputableIntegers

theorem Kourovka.MetabelianEnumeration.ComputableFourierMotzkin.combine_coeff (p : RowCode × RowCode) (i : ℕ) :
    coeff (combine p) i = combineCoeff p (i + 1) := by sorry
