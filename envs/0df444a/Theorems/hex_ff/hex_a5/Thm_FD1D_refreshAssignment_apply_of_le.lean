-- Prove2me | Theorems.hex_ff.hex_a5.Thm_FD1D_refreshAssignment_apply_of_le
-- name    : FD1D.refreshAssignment_apply_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:40.450631+00:00
-- url     : https://prove2.me/theorems/ffa591df-1b41-5398-b9c1-03d3f2f76a56
-- title:
--   FD1 D: refresh Assignment apply of le
-- statement:
--   The FD1 D construction uses the refresh Assignment apply of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L49-L53
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L49-L53

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators

theorem FD1D.refreshAssignment_apply_of_le {ι : Type*} {m k : ℕ}
    (initial replenishment : Assignment ι m) (j : Fin m)
    (hj : k ≤ j.val) :
    refreshAssignment initial replenishment k j = initial j := by sorry
