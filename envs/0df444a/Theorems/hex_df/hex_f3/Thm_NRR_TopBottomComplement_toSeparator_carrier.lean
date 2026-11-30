-- Prove2me | Theorems.hex_df.hex_f3.Thm_NRR_TopBottomComplement_toSeparator_carrier
-- name    : NRR.TopBottomComplement.toSeparator_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:51:39.271095+00:00
-- url     : https://prove2.me/theorems/dff3dd44-96d9-53ea-9f28-db6ea9747dc6
-- title:
--   Top Bottom Complement: to Separator carrier
-- statement:
--   The Top Bottom Complement construction uses the to Separator carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Complement.lean#L59-L63
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Complement.lean#L59-L63

import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
import Definitions.hex_c5.hex_8b.Def_NRR_Multivalued_Separator_Complement
set_option autoImplicit true
open NRR
open NRR.TopBottomComplement
variable {X : Type*} [TopologicalSpace X]
variable {carrier : Set (X × SignedInterval)}

theorem NRR.TopBottomComplement.toSeparator_carrier
    (D : TopBottomComplement X carrier)
    (hcarrier : IsClosed carrier) :
    (D.toSeparator hcarrier).carrier = carrier := by sorry

attribute [defeq] NRR.TopBottomComplement.toSeparator_carrier
