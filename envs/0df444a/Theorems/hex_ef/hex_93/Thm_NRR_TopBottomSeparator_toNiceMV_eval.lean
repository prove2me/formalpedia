-- Prove2me | Theorems.hex_ef.hex_93.Thm_NRR_TopBottomSeparator_toNiceMV_eval
-- name    : NRR.TopBottomSeparator.toNiceMV_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:03:32.309826+00:00
-- url     : https://prove2.me/theorems/ef93ea70-86a8-5d21-ad4b-3ccf9f7670cd
-- title:
--   Top Bottom Separator: to Nice MV eval
-- statement:
--   The Top Bottom Separator construction uses the to Nice MV eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/ToNiceMV.lean#L38-L42
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/ToNiceMV.lean#L38-L42

import Definitions.hex_3d.hex_e6.Def_NRR_Multivalued_Separator_SignedDistance
import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
import Definitions.hex_6e.hex_08.Def_NRR_Multivalued_Separator_ToNiceMV
set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [MetricSpace X] [Nonempty X]

theorem NRR.TopBottomSeparator.toNiceMV_eval
    (S : TopBottomSeparator X)
    (x : X) (t : SignedInterval) :
    S.toNiceMV.eval x t = S.signedDistance (x, t) := by sorry

attribute [defeq] NRR.TopBottomSeparator.toNiceMV_eval
