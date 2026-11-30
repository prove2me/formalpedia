-- Prove2me | Theorems.hex_e2.hex_89.Thm_NRR_TopBottomSeparator_upper_subset_compl
-- name    : NRR.TopBottomSeparator.upper_subset_compl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:53:16.587791+00:00
-- url     : https://prove2.me/theorems/e289eb4c-48ca-57d6-99e4-1e394f0db125
-- title:
--   Top Bottom Separator: upper subset compl
-- statement:
--   The upper region is contained in the carrier complement.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Basic.lean#L72-L76
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Separator/Basic.lean#L72-L76

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [TopologicalSpace X]

theorem NRR.TopBottomSeparator.upper_subset_compl
    (S : TopBottomSeparator X) :
    S.upper ⊆ S.carrierᶜ := by sorry
