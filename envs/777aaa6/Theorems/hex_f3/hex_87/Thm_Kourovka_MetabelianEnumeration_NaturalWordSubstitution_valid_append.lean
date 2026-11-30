-- Prove2me | Theorems.hex_f3.hex_87.Thm_Kourovka_MetabelianEnumeration_NaturalWordSubstitution_valid_append
-- name    : Kourovka.MetabelianEnumeration.NaturalWordSubstitution.valid_append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T07:46:35.14379+00:00
-- url     : https://prove2.me/theorems/f387b57e-39b3-49a1-884d-903a42d53466
-- title:
--   Natural Word Substitution: valid append
-- statement:
--   The Natural Word Substitution construction uses the valid append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Achxy/k-17-124/blob/16624b89b2bb8c8c61f023bd153c6c60707720f3/Kourovka/Certificates/NaturalWordSubstitution.lean#L96-L99
-- source:
--   https://github.com/Achxy/k-17-124/blob/16624b89b2bb8c8c61f023bd153c6c60707720f3/Kourovka/Certificates/NaturalWordSubstitution.lean#L96-L99

import Definitions.hex_fe.hex_ba.Def_Kourovka_Computability_ComputablePresentations
import Definitions.hex_00.hex_1d.Def_Kourovka_Presentations_RelatorCodes
import Mathlib.Data.List.GetD
import Definitions.hex_e3.hex_21.Def_Kourovka_Certificates_NaturalWordSubstitution
set_option autoImplicit true
open Kourovka Kourovka.MetabelianEnumeration Kourovka.MetabelianEnumeration.NaturalWordSubstitution
open ComputableWords ComputablePresentations

theorem Kourovka.MetabelianEnumeration.NaturalWordSubstitution.valid_append {n : ℕ} {u v : Word} (hu : ValidWord n u) (hv : ValidWord n v) :
    ValidWord n (u ++ v) := by sorry
