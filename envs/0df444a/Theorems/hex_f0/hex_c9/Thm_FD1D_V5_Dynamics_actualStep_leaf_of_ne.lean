-- Prove2me | Theorems.hex_f0.hex_c9.Thm_FD1D_V5_Dynamics_actualStep_leaf_of_ne
-- name    : FD1D.V5.Dynamics.actualStep_leaf_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:53:12.098732+00:00
-- url     : https://prove2.me/theorems/f0c93706-c8ea-53d8-b381-7e6c287a8266
-- title:
--   Dynamics: actual Step leaf of ne
-- statement:
--   The Dynamics construction uses the actual Step leaf of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean#L101-L106
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean#L101-L106

import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Definitions.hex_2b.hex_4d.Def_FD1D_UniformArrival
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5 FD1D.V5.Dynamics
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.actualStep_leaf_of_ne
    (a : ℝ) (C : SupplyConfiguration L m) (fallback : Fin m)
    (u v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (j : Fin m)
    (hj : j ≠ selectedSupplyLabel a C fallback u) :
    (actualStep a C fallback u v hv).leaf j = C.leaf j := by sorry
