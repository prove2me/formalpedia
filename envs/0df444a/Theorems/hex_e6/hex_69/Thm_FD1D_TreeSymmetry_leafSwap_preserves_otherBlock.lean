-- Prove2me | Theorems.hex_e6.hex_69.Thm_FD1D_TreeSymmetry_leafSwap_preserves_otherBlock
-- name    : FD1D.TreeSymmetry.leafSwap_preserves_otherBlock
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:43.432429+00:00
-- url     : https://prove2.me/theorems/e6692090-14bd-4c39-93d1-a09bcaf542fe
-- title:
--   Tree Symmetry: leaf Swap preserves other Block
-- statement:
--   The Tree Symmetry construction uses the leaf Swap preserves other Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L463-L471
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L463-L471

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry

theorem FD1D.TreeSymmetry.leafSwap_preserves_otherBlock
    {d n : ℕ} (v : DyadicNode d) (u : DyadicNode (d + 1))
    (hleft : u ≠ leftChild v) (hright : u ≠ rightChild v)
    (w : DyadicNode ((d + 1) + n)) :
    subtreeSwap v n w ∈
        leafBlock (show d + 1 ≤ (d + 1) + n by omega) u ↔
      w ∈ leafBlock (show d + 1 ≤ (d + 1) + n by omega) u := by sorry
