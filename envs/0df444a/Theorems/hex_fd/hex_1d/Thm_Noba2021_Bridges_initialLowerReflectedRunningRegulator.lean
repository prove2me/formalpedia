-- Prove2me | Theorems.hex_fd.hex_1d.Thm_Noba2021_Bridges_initialLowerReflectedRunningRegulator
-- name    : Noba2021.Bridges.initialLowerReflectedRunningRegulator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:47:15.254027+00:00
-- url     : https://prove2.me/theorems/fd1db8f8-7597-5b86-8d06-be900b0809c6
-- title:
--   Initial one-sided cash from the running infimum with the time-zero atom
-- statement:
--   For a reserve x and zero prehistory, the lower one-sided regulator on nonnegative times is the positive part of the running shortfall. In particular any initial injection is explicit.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Theorems.hex_91.hex_2d.Thm_Noba2021_Bridges_shiftedRealRunningSup
import Theorems.hex_d3.hex_db.Thm_Noba2021_Bridges_runningOverrunCompensation
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.initialLowerReflectedRunningRegulator (p : ℝ≥0 → ℝ) (hp : IsCadlag p) (h0 : p 0=0) (x : ℝ) :
    let Y (t : ℝ) := if t<0 then 0 else x+p t.toNNReal
    ∀ t : ℝ, updR Y (fun _ => 0) t =
      if t<0 then 0 else max 0 (LevyExtrema.SBA.runSup (fun u => -p u) t.toNNReal-x) := by sorry
