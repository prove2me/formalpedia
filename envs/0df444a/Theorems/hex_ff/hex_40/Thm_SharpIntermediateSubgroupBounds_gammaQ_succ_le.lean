-- Prove2me | Theorems.hex_ff.hex_40.Thm_SharpIntermediateSubgroupBounds_gammaQ_succ_le
-- name    : SharpIntermediateSubgroupBounds.gammaQ_succ_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T05:44:54.53432+00:00
-- url     : https://prove2.me/theorems/ff40c7cd-a00b-4a24-b0db-8d07f218ce73
-- title:
--   Sharp Intermediate Subgroup Bounds: gamma Q succ le
-- statement:
--   Adding a factor can only decrease the finite Euler product.
--
--   Source: https://github.com/sebastienpalcoux/sharp-intermediate-subgroup-bounds/blob/522d6dfcb5d25d47455375e3df0f8a561b7b780b/SharpIntermediateSubgroupBounds/Escape.lean#L421-L425
-- source:
--   https://github.com/sebastienpalcoux/sharp-intermediate-subgroup-bounds/blob/522d6dfcb5d25d47455375e3df0f8a561b7b780b/SharpIntermediateSubgroupBounds/Escape.lean#L421-L425

import Definitions.hex_e6.hex_6c.Def_SharpIntermediateSubgroupBounds_Tree
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Order
import Mathlib.Tactic.Ring
import Definitions.hex_1c.hex_38.Def_SharpIntermediateSubgroupBounds_Escape
set_option autoImplicit true
open SharpIntermediateSubgroupBounds
open scoped BigOperators
noncomputable section
universe u
variable {G : Type u} [Group G] [Fintype G]
attribute [local instance] SharpIntermediateSubgroupBounds.subgroupDecidableEq

theorem SharpIntermediateSubgroupBounds.gammaQ_succ_le {p r : ℕ} (hp : 1 < p) :
    gammaQ p (r + 1) ≤ gammaQ p r := by sorry
