-- Prove2me | Theorems.hex_e1.hex_64.Thm_Noba2021_Bridges_restartDriverPath
-- name    : Noba2021.Bridges.restartDriverPath
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:14:06.58415+00:00
-- url     : https://prove2.me/theorems/e16480df-df25-52d1-b2c8-7ff07d492741
-- title:
--   Càdlàg driver for restarted reflection
-- statement:
--   Holding the stopped driver constant before the restart preserves the deterministic reflection hypotheses.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.restartDriverPath (Y : ℝ → ℝ) (s c b : ℝ) (hs : 0 ≤ s) (hb : 0 < b)
    (hB : Y s+c ∈ Icc 0 b)
    (hY : ∀ t, ContinuousWithinAt Y (Ici t) t)
    (hYl : ∀ t, ∃ l, Tendsto Y (𝓝[<] t) (𝓝 l)) :
    PathHyp (fun t => Y (max s t)+c) b := by sorry
