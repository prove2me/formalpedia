-- Prove2me | Theorems.hex_f5.hex_43.Thm_FD1D_RefreshSupply_refresh_location
-- name    : FD1D.RefreshSupply.refresh_location
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:05:46.25763+00:00
-- url     : https://prove2.me/theorems/f54318dc-2c89-454e-84cc-d1406c5dc8d0
-- title:
--   Refresh Supply: refresh location
-- statement:
--   The Refresh Supply construction uses the refresh location property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L175-L179
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L175-L179

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.RefreshSupply

theorem FD1D.RefreshSupply.refresh_location {L m : ℕ}
    (initial replenishment : RefreshSupply L m) (k : ℕ) (j : Fin m) :
    (initial.refresh replenishment k).location j =
      refreshAssignment initial.location replenishment.location k j := by sorry

attribute [defeq] FD1D.RefreshSupply.refresh_location
