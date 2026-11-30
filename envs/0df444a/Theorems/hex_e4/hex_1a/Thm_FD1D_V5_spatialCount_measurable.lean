-- Prove2me | Theorems.hex_e4.hex_1a.Thm_FD1D_V5_spatialCount_measurable
-- name    : FD1D.V5.spatialCount_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:31:06.510051+00:00
-- url     : https://prove2.me/theorems/e41a0016-4bfa-42bf-b6a6-f8a3a69d77ef
-- title:
--   V5: spatial Count measurable
-- statement:
--   The V5 construction uses the spatial Count measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L104-L119
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousState.lean#L104-L119

import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5

theorem FD1D.V5.spatialCount_measurable (L : ℕ) :
    Measurable (spatialCount L :
      SpatialState m → InventoryState (DyadicNode L) m) := by sorry
