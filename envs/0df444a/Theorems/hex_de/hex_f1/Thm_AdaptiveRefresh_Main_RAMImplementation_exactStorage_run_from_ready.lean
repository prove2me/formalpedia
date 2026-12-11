-- Prove2me | Theorems.hex_de.hex_f1.Thm_AdaptiveRefresh_Main_RAMImplementation_exactStorage_run_from_ready
-- name    : AdaptiveRefresh.Main.RAMImplementation.exactStorage_run_from_ready
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T21:11:05.481038+00:00
-- url     : https://prove2.me/theorems/def11fbd-d870-5388-8877-7daba6ccfd60
-- title:
--   Execute exact storage from a ready state
-- statement:
--   From the first yield the exact-storage loop terminates, reports the live graph up to permutation at every output, and charges twenty-seven instructions per completed deletion.

import Definitions.hex_72.hex_0a.Def_AdaptiveRefresh_Main_RAMExactState
open VehicleRoutingSurvey.Routing MeasureTheory AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.exactStorage_run_from_ready (n m T base : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (hready : ExactStorageReady base s)
    (hg : ValidGraph n G) (hlive : s.G = G) (hout : s.outputs = []) :
    let step := onlineStep exactStorageOnlineProgram n m 0 T η G true S ω
    ∃ k ≤ 27*T+1, (step^[k] s).done = true ∧ (step^[k] s).machine.halted = false ∧
      (step^[k] s).outputs ≠ [] ∧ ExactTimedOutputs G (s.work+1) (step^[k] s).outputs := by sorry
