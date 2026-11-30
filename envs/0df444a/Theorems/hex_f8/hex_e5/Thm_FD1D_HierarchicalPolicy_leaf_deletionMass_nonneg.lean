-- Prove2me | Theorems.hex_f8.hex_e5.Thm_FD1D_HierarchicalPolicy_leaf_deletionMass_nonneg
-- name    : FD1D.HierarchicalPolicy.leaf_deletionMass_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:08.543597+00:00
-- url     : https://prove2.me/theorems/f8e5617a-6342-5b1d-915b-abbb04155fc7
-- title:
--   Hierarchical Policy: leaf deletion Mass nonneg
-- statement:
--   The Hierarchical Policy construction uses the leaf deletion Mass nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L233-L236
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L233-L236

import Definitions.hex_d2.hex_be.Def_FD1D_Hazard
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
set_option autoImplicit true
open FD1D
noncomputable section
open FD1D.HierarchicalPolicy
open LocalHazard
variable {L m : ℕ}

theorem FD1D.HierarchicalPolicy.leaf_deletionMass_nonneg (I : AggregatedInventory L m)
    {a : ℝ} (ha : 0 < a) (hm : 0 < m) (v : DyadicNode L) :
    0 ≤ deletionMass I a L v := by sorry
