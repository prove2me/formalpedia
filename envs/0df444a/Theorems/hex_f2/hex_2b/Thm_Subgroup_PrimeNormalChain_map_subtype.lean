-- Prove2me | Theorems.hex_f2.hex_2b.Thm_Subgroup_PrimeNormalChain_map_subtype
-- name    : Subgroup.PrimeNormalChain.map_subtype
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:05:06.313818+00:00
-- url     : https://prove2.me/theorems/f22b78e6-1bd7-55cb-8f22-cdf2767991c2
-- title:
--   Prime Normal Chain: map subtype
-- statement:
--   Regard a chain in the abstract group `H` as a chain ending at the
--   ambient subgroup `H`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimeNormalChain.lean#L51-L61
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/PrimeNormalChain.lean#L51-L61

module
public import Mathlib.GroupTheory.IndexNormal
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
set_option autoImplicit true
@[expose] public section
public section
open Subgroup
universe u v
open Subgroup.PrimeNormalChain

theorem Subgroup.PrimeNormalChain.map_subtype {G : Type u} [Group G] (H : Subgroup G)
    (c : PrimeNormalChain (⊤ : Subgroup H)) : PrimeNormalChain H := by sorry
