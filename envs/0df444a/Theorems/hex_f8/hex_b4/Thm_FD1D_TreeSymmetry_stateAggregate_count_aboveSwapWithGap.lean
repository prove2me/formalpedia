-- Prove2me | Theorems.hex_f8.hex_b4.Thm_FD1D_TreeSymmetry_stateAggregate_count_aboveSwapWithGap
-- name    : FD1D.TreeSymmetry.stateAggregate_count_aboveSwapWithGap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:19:14.692053+00:00
-- url     : https://prove2.me/theorems/f8b4ba9c-cfdd-5074-91fa-e862482766da
-- title:
--   Tree Symmetry: state Aggregate count above Swap With Gap
-- statement:
--   The Tree Symmetry construction uses the state Aggregate count above Swap With Gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L855-L863
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L855-L863

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard

theorem FD1D.TreeSymmetry.stateAggregate_count_aboveSwapWithGap
    {d L m : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L)
    (x : InventoryState (DyadicNode L) m)
    {k : ℕ} (hkd : k ≤ d) (w : DyadicNode k) :
    (stateAggregate (inventorySwapWithGap v r hlevel x)).count k w =
      (stateAggregate x).count k w := by sorry
