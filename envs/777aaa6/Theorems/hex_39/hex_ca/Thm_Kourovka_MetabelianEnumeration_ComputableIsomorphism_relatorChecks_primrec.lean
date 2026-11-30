-- Prove2me | Theorems.hex_39.hex_ca.Thm_Kourovka_MetabelianEnumeration_ComputableIsomorphism_relatorChecks_primrec
-- name    : Kourovka.MetabelianEnumeration.ComputableIsomorphism.relatorChecks_primrec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T07:46:47.300614+00:00
-- url     : https://prove2.me/theorems/39cad958-ce65-45d3-90bc-5f91e90b116f
-- title:
--   Computable Isomorphism: relator Checks primrec
-- statement:
--   The Computable Isomorphism construction uses the relator Checks primrec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Achxy/k-17-124/blob/16624b89b2bb8c8c61f023bd153c6c60707720f3/Kourovka/Certificates/ComputableIsomorphism.lean#L45-L49
-- source:
--   https://github.com/Achxy/k-17-124/blob/16624b89b2bb8c8c61f023bd153c6c60707720f3/Kourovka/Certificates/ComputableIsomorphism.lean#L45-L49

import Definitions.hex_47.hex_2c.Def_Kourovka_Certificates_NaturalWordCertificates
import Definitions.hex_52.hex_2f.Def_Kourovka_Certificates_ComputableIsomorphism
set_option autoImplicit true
open Kourovka Kourovka.MetabelianEnumeration Kourovka.MetabelianEnumeration.ComputableIsomorphism
open NaturalWordSubstitution NaturalWordCertificates ComputablePresentations

theorem Kourovka.MetabelianEnumeration.ComputableIsomorphism.relatorChecks_primrec : Primrec relatorChecks := by sorry
