-- Prove2me | Theorems.hex_e6.hex_2f.Thm_NRR_TopBottomSeparator_pullback_carrier
-- name    : NRR.TopBottomSeparator.pullback_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:03:30.07254+00:00
-- url     : https://prove2.me/theorems/e62fe5a4-8c93-59ed-8f8c-c2122baf65d3
-- title:
--   Top Bottom Separator: pullback carrier
-- statement:
--   The Top Bottom Separator construction uses the pullback carrier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/ToNiceMV.lean#L84-L88
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/ToNiceMV.lean#L84-L88

import Definitions.hex_3d.hex_e6.Def_NRR_Multivalued_Separator_SignedDistance
import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
import Definitions.hex_6e.hex_08.Def_NRR_Multivalued_Separator_ToNiceMV
set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem NRR.TopBottomSeparator.pullback_carrier
    (S : TopBottomSeparator X) (f : C(Y, X)) :
    (S.pullback f).carrier =
      (fun z : Y × SignedInterval => (f z.1, z.2)) ⁻¹' S.carrier := by sorry
