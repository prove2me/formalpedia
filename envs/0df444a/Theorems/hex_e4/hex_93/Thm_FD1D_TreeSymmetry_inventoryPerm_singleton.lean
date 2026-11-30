-- Prove2me | Theorems.hex_e4.hex_93.Thm_FD1D_TreeSymmetry_inventoryPerm_singleton
-- name    : FD1D.TreeSymmetry.inventoryPerm_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T08:12:34.753492+00:00
-- url     : https://prove2.me/theorems/e4933c35-26e1-4c43-ac5c-340bdcdf37d8
-- title:
--   Tree Symmetry: inventory Perm singleton
-- statement:
--   The Tree Symmetry construction uses the inventory Perm singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L280-L286
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L280-L286

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry

theorem FD1D.TreeSymmetry.inventoryPerm_singleton
    {L : ℕ} (e : Equiv.Perm (DyadicNode L)) (w : DyadicNode L) :
    inventoryPerm e (singletonInventoryState w) =
      singletonInventoryState (e w) := by sorry
