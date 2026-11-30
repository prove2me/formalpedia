-- Prove2me | Theorems.hex_fb.hex_29.Thm_NRR_NiceMV_reflect_zero_iff
-- name    : NRR.NiceMV.reflect_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:56:07.580979+00:00
-- url     : https://prove2.me/theorems/fb29c50e-1f79-5088-be28-5540b877bd31
-- title:
--   Nice MV: reflect zero iff
-- statement:
--   The Nice MV construction uses the reflect zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Operations.lean#L142-L146
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/Operations.lean#L142-L146

import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
set_option autoImplicit true
open NRR
open NRR.NiceMV
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem NRR.NiceMV.reflect_zero_iff
    (φ : NiceMV X) (x : X) (t : SignedInterval) :
    φ.reflect.Zero x t ↔
      φ.Zero x (SignedInterval.neg t) := by sorry
