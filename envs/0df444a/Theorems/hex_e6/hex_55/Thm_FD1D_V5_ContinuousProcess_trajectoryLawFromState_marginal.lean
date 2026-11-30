-- Prove2me | Theorems.hex_e6.hex_55.Thm_FD1D_V5_ContinuousProcess_trajectoryLawFromState_marginal
-- name    : FD1D.V5.ContinuousProcess.trajectoryLawFromState_marginal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:30:47.372438+00:00
-- url     : https://prove2.me/theorems/e65544cb-f207-5a15-bf10-302e73d6a486
-- title:
--   Continuous Process: trajectory Law From State marginal
-- statement:
--   Fixed-state trajectory coordinates have the corresponding process laws.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L399-L404
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L399-L404

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.trajectoryLawFromState_marginal
    (s₀ : SpatialState m) (a : ℝ) (fallback : Fin m) (t : ℕ) :
    Measure.map (fun path : ℕ → ProcessState m => path t)
        (trajectoryLawFromState (L := L) s₀ a fallback) =
      processLawFromState (L := L) s₀ a fallback t := by sorry
