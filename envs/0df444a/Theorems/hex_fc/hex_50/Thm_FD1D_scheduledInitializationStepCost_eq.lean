-- Prove2me | Theorems.hex_fc.hex_50.Thm_FD1D_scheduledInitializationStepCost_eq
-- name    : FD1D.scheduledInitializationStepCost_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:28:38.21185+00:00
-- url     : https://prove2.me/theorems/fc5076d2-f2b0-4818-8fd8-013acaae5cfb
-- title:
--   FD1 D: scheduled Initialization Step Cost eq
-- statement:
--   The scheduled step always matches the still-unrefreshed original label.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L263-L271
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Refresh.lean#L263-L271

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators

theorem FD1D.scheduledInitializationStepCost_eq {L m : ℕ}
    (initial : RefreshSupply L m)
    (R : ReplenishmentCoordinates L m)
    (ω : DyadicAssignment L m)
    (demand : Fin m → ℝ) (j : Fin m) :
    scheduledInitializationStepCost initial R ω demand j =
      |demand j - initial.location j| := by sorry
