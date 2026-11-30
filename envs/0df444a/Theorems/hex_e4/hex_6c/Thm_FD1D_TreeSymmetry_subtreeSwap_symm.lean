-- Prove2me | Theorems.hex_e4.hex_6c.Thm_FD1D_TreeSymmetry_subtreeSwap_symm
-- name    : FD1D.TreeSymmetry.subtreeSwap_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:05:18.497494+00:00
-- url     : https://prove2.me/theorems/e46cd32a-876c-59e9-9e9c-a4629f716786
-- title:
--   Tree Symmetry: subtree Swap symm
-- statement:
--   The Tree Symmetry construction uses the subtree Swap symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L94-L99
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L94-L99

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry

theorem FD1D.TreeSymmetry.subtreeSwap_symm {d r : ℕ} (v : DyadicNode d) :
    (subtreeSwap v r).symm = subtreeSwap v r := by sorry
