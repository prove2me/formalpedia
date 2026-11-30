-- Prove2me | Theorems.hex_ee.hex_da.Thm_FD1D_TreeSymmetry_leafSwap_symm
-- name    : FD1D.TreeSymmetry.leafSwap_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:07:43.507976+00:00
-- url     : https://prove2.me/theorems/eeda2c47-c985-5469-910c-2001c0a6b776
-- title:
--   Tree Symmetry: leaf Swap symm
-- statement:
--   The Tree Symmetry construction uses the leaf Swap symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L230-L235
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Symmetry.lean#L230-L235

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry

theorem FD1D.TreeSymmetry.leafSwap_symm {d L : ℕ} (hdL : d < L) (v : DyadicNode d) :
    (leafSwap hdL v).symm = leafSwap hdL v := by sorry
