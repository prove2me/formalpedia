-- Prove2me | Theorems.hex_e4.hex_f3.Thm_NRR_TopBottomSeparator_top_not_mem_carrier
-- name    : NRR.TopBottomSeparator.top_not_mem_carrier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:54:17.089403+00:00
-- url     : https://prove2.me/theorems/e4f3523f-4b23-5143-bb55-a65981117d6b
-- title:
--   Top Bottom Separator: top not mem carrier
-- statement:
--   The top boundary point at `x` is not in the carrier.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Basic.lean#L134-L137
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Basic.lean#L134-L137

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]

theorem NRR.TopBottomSeparator.top_not_mem_carrier
    (S : TopBottomSeparator X) (x : X) :
    (x, SignedInterval.right) ∉ S.carrier := by sorry
