-- Prove2me | Theorems.hex_e9.hex_4a.Thm_FD1D_TreeSymmetry_subtreeSwap_zero_of_ne
-- name    : FD1D.TreeSymmetry.subtreeSwap_zero_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:02:57.255143+00:00
-- url     : https://prove2.me/theorems/e94a561b-fc37-46b8-9f95-1d1b10c0aff4
-- title:
--   Tree Symmetry: subtree Swap zero of ne
-- statement:
--   The Tree Symmetry construction uses the subtree Swap zero of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L52-L56
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L52-L56

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry

theorem FD1D.TreeSymmetry.subtreeSwap_zero_of_ne {d : ℕ} (v : DyadicNode d)
    {w : DyadicNode (d + 1)}
    (hleft : w ≠ leftChild v) (hright : w ≠ rightChild v) :
    subtreeSwap v 0 w = w := by sorry
