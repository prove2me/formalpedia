-- Prove2me | Theorems.hex_f9.hex_9f.Thm_FD1D_refreshAssignment_preserves_refreshed
-- name    : FD1D.refreshAssignment_preserves_refreshed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:58:04.402085+00:00
-- url     : https://prove2.me/theorems/f99fef65-73be-534f-a8d3-4df1ca8beacf
-- title:
--   FD1 D: refresh Assignment preserves refreshed
-- statement:
--   Advancing the schedule cannot alter a previously refreshed label.  Both
--   sides equal that label's prescribed replenishment.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L73-L79
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L73-L79

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators

theorem FD1D.refreshAssignment_preserves_refreshed {ι : Type*} {m k : ℕ}
    (initial replenishment : Assignment ι m) (j : Fin m)
    (hj : j.val < k) :
    refreshAssignment initial replenishment (k + 1) j =
      refreshAssignment initial replenishment k j := by sorry
