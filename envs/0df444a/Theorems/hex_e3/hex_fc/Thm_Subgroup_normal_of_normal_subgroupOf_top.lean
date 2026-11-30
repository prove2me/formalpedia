-- Prove2me | Theorems.hex_e3.hex_fc.Thm_Subgroup_normal_of_normal_subgroupOf_top
-- name    : Subgroup.normal_of_normal_subgroupOf_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:24:47.627128+00:00
-- url     : https://prove2.me/theorems/e3fca224-d7c3-4a51-bcd5-d07f15224e00
-- title:
--   Subgroup: normal of normal subgroup Of top
-- statement:
--   A subgroup whose copy inside `⊤` is normal is normal.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimeNormalChain.lean#L104-L110
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimeNormalChain.lean#L104-L110

module
public import Mathlib.GroupTheory.IndexNormal
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
set_option autoImplicit true
@[expose] public section
public section
open Subgroup
universe u v

theorem Subgroup.normal_of_normal_subgroupOf_top {G : Type u} [Group G] {L : Subgroup G}
    (h : (L.subgroupOf ⊤).Normal) : L.Normal := by sorry
