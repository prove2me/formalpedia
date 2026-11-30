-- Prove2me | Theorems.hex_e0.hex_72.Thm_ULHC_T_runT_time_le
-- name    : ULHC.T.runT_time_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T04:17:37.389987+00:00
-- url     : https://prove2.me/theorems/e072a1d5-5082-4faa-8569-1b6d3456cb11
-- title:
--   T: run T time le
-- statement:
--   The T construction uses the run T time le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Timed/Alg.lean#L265-L281
-- source:
--   https://github.com/zzyzek/SolidGridGraphHamiltonianCycle2D-Lean/blob/ff168b1a209d760cb25b5b85c7f7059ee34bff97/ULHC/Timed/Alg.lean#L265-L281

import Definitions.hex_d8.hex_b3.Def_ULHC_Timed_Strips
import Definitions.hex_90.hex_19.Def_ULHC_Timed_MinPath
import Definitions.hex_17.hex_8a.Def_ULHC_Timed_TwoFactor
import Definitions.hex_95.hex_40.Def_ULHC_CostAlg
import Definitions.hex_fe.hex_26.Def_ULHC_Timed_Alg
set_option autoImplicit true
open ULHC ULHC.T
open Finset

theorem ULHC.T.runT_time_le (V : Finset Pt) : ∀ k G, (runT V k G).time ≤ runCost V k G
  := by sorry
