-- Prove2me | Theorems.hex_e4.hex_f1.Thm_Erdos274_exists_minimal_normal_ne_bot
-- name    : Erdos274.exists_minimal_normal_ne_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:22:50.805467+00:00
-- url     : https://prove2.me/theorems/e4f1dde1-bb07-55f7-b523-b507171e03ea
-- title:
--   Erdos274: exists minimal normal ne bot
-- statement:
--   Every nontrivial finite group has a **minimal nontrivial normal subgroup**: a normal
--   subgroup `M ≠ ⊥` such that every nontrivial normal subgroup contained in `M` equals `M`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/MinimalNormal.lean#L38-L49
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/MinimalNormal.lean#L38-L49

module
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Order.Preorder.Finite
public import Definitions.hex_0a.hex_b9.Def_Erdos274_FiniteGroup_MinimalNormal
set_option autoImplicit true
@[expose] public section
public section
open scoped IsMulCommutative
open Erdos274

theorem Erdos274.exists_minimal_normal_ne_bot (L : Type*) [Group L] [Finite L] [Nontrivial L] :
    ∃ M : Subgroup L, M.Normal ∧ M ≠ ⊥ ∧
      ∀ N : Subgroup L, N.Normal → N ≠ ⊥ → N ≤ M → N = M := by sorry
