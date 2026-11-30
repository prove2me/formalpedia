-- Prove2me | Theorems.hex_fc.hex_e2.Thm_Subgroup_PrimeNormalChain_of_isSolvable
-- name    : Subgroup.PrimeNormalChain.of_isSolvable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:46.631705+00:00
-- url     : https://prove2.me/theorems/fce2490d-8273-56b6-b838-8ee3cebaea94
-- title:
--   Prime Normal Chain: of is Solvable
-- statement:
--   **A finite solvable group has a prime-normal chain**: a composition
--   series from `⊥` to `⊤` whose successive quotients have prime order.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/SolvablePrimeNormalChain.lean#L61-L63
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/SolvablePrimeNormalChain.lean#L61-L63

module
public import Definitions.hex_da.hex_a8.Def_Erdos274_FiniteGroup_MaximalNormal
public import Definitions.hex_b0.hex_1b.Def_Erdos274_FiniteGroup_PrimeNormalChain
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Definitions.hex_7a.hex_2f.Def_Erdos274_FiniteGroup_SolvablePrimeNormalChain
set_option autoImplicit true
@[expose] public section
public section
open Subgroup
universe u

theorem Subgroup.PrimeNormalChain.of_isSolvable (G : Type u) [Group G] [Finite G]
    [Group.IsSolvable G] : Subgroup.PrimeNormalChain (⊤ : Subgroup G) := by sorry
