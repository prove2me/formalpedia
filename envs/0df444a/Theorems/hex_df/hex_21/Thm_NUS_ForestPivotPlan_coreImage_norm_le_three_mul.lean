-- Prove2me | Theorems.hex_df.hex_21.Thm_NUS_ForestPivotPlan_coreImage_norm_le_three_mul
-- name    : NUS.ForestPivotPlan.coreImage_norm_le_three_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:27:09.475876+00:00
-- url     : https://prove2.me/theorems/df214d1d-cf1d-5b91-813a-1ffb58a35b88
-- title:
--   Forest Pivot Plan: core Image norm le three mul
-- statement:
--   Every forest substitution changes the core by at most three row norms.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3093-L3098
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L3093-L3098

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.ForestPivotPlan
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {st : CompressionState S P C V} {R : ℤ}

theorem NUS.ForestPivotPlan.coreImage_norm_le_three_mul (plan : ForestPivotPlan st R) (hR : 0 ≤ R)
    (v : V) : (∑ c : C, |plan.coreImage v c|) ≤ 3 * R := by sorry
