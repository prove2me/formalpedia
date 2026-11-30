-- Prove2me | Theorems.hex_f1.hex_7d.Thm_NRR_TopBottomComplement_toSeparator_lower
-- name    : NRR.TopBottomComplement.toSeparator_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:51:41.067013+00:00
-- url     : https://prove2.me/theorems/f17da81c-2d00-5eb0-9515-2ebcb7745667
-- title:
--   Top Bottom Complement: to Separator lower
-- statement:
--   The Top Bottom Complement construction uses the to Separator lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Complement.lean#L65-L69
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Complement.lean#L65-L69

import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
import Definitions.hex_c5.hex_8b.Def_NRR_Multivalued_Separator_Complement
set_option autoImplicit true
open NRR
open NRR.TopBottomComplement
variable {X : Type*} [TopologicalSpace X]
variable {carrier : Set (X × SignedInterval)}

theorem NRR.TopBottomComplement.toSeparator_lower
    (D : TopBottomComplement X carrier)
    (hcarrier : IsClosed carrier) :
    (D.toSeparator hcarrier).lower = D.lower := by sorry

attribute [defeq] NRR.TopBottomComplement.toSeparator_lower
