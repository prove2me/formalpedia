-- Prove2me | Theorems.hex_ec.hex_c6.Thm_AdaptiveRefresh_Main_Reduction_scheduler_calibration_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_calibration_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T13:54:27.65623+00:00
-- url     : https://prove2.me/theorems/ecc67b16-255f-5651-a4ce-363533c5f11c
-- title:
--   The replay and scan handlers preserve their calibration registers
-- statement:
--   Core instructions that avoid the reserved registers preserve calibration across guarded execution, including the scan, retire, and replay blocks.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_b6.hex_af.Def_AdaptiveRefresh_Main_Reduction_SchedulerCalibration

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1350000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_calibration_specifications :
  (∀ (s : ArithmeticState),
    SchedulerCalibrationFrame s s) ∧
  (∀ {s t u : ArithmeticState}
    (prior : SchedulerCalibrationFrame s t) (next : SchedulerCalibrationFrame t u),
    SchedulerCalibrationFrame s u) ∧
  (∀ {bits floor strength : ℕ} {s t : ArithmeticState}
    (ready : BernsteinReplayCalibrated bits floor strength s) (frame : SchedulerCalibrationFrame s t),
    BernsteinReplayCalibrated bits floor strength t) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {s : InteractionState} {op : ArithmeticInstruction}
    (fetch : P[s.machine.pc]? = some (.core op))
    (safe : SchedulerCalibrationInstruction op),
    SchedulerCalibrationFrame s.machine (onlineStep P n m 0 T ε G false S ω s).machine) ∧
  (∀ {P : OnlineProgram} {n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {s : InteractionState}
    (scope : ∀ i < ticks,
      let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      ∃ op : ArithmeticInstruction, P[q.machine.pc]? = some (.core op) ∧ SchedulerCalibrationInstruction op),
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine) ∧
  (∀ {P pre post : OnlineProgram} {block : List ArithmeticInstruction}
    {n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {s : InteractionState}
    (layout : P = pre++block.map .core++post)
    (checked : ∀ op ∈ block, SchedulerCalibrationInstruction op)
    (window : ∀ i < ticks,
      let q := (onlineStep P n m 0 T ε G false S ω)^[i] s
      pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+block.length),
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine) ∧
  (∀ (atPC : ℕ) (op : ArithmeticInstruction)
    (safe : SchedulerCalibrationInstruction op),
    SchedulerCalibrationInstruction (relocateBranch atPC op)) ∧
  (∀ (base retire replay : ℕ),
    ∀ op ∈ schedulerFramePrepassCode base retire replay, SchedulerCalibrationInstruction op) ∧
  (∀ (base finish erase birth : ℕ),
    ∀ op ∈ schedulerFrameReplayCode base finish erase birth, SchedulerCalibrationInstruction op) ∧
  (∀ (base dispatch : ℕ),
    ∀ inst ∈ schedulerRetireCode base dispatch, ∃ op, inst = .core op ∧ SchedulerCalibrationInstruction op) ∧
  (∀ {P pre block post : OnlineProgram}
    {n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {s : InteractionState}
    (layout : P = pre ++ block ++ post)
    (checked : ∀ inst ∈ block, ∃ op, inst = .core op ∧ SchedulerCalibrationInstruction op)
    (running : ((onlineStep (bernsteinGuardedBlock pre.length block) n m 0 T ε G false S ω)^[ticks] s).done = false)
    (live : ((onlineStep (bernsteinGuardedBlock pre.length block) n m 0 T ε G false S ω)^[ticks] s).machine.halted = false),
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine) ∧
  (∀ {P pre post : OnlineProgram} {code : ℕ → OnlineProgram}
    {n m T ticks : ℕ} {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {s : InteractionState}
    (layout : P = pre ++ code pre.length ++ post)
    (checked : ∀ inst ∈ code pre.length, ∃ op, inst = .core op ∧ SchedulerCalibrationInstruction op)
    (running : s.done = false)
    (localRun : ∀ padding : OnlineProgram, padding.length = pre.length →
      let q := (onlineStep (padding ++ code padding.length) n m 0 T ε G false S ω)^[ticks] s
      q = {s with machine := q.machine, work := s.work+ticks} ∧ q.machine.halted = false),
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine) ∧
  (∀ {P pre post : OnlineProgram} {retire replay n m T ticks : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape} {s : InteractionState}
    (layout : P = pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post)
    (running : s.done = false)
    (localRun : ∀ padding : OnlineProgram, padding.length = pre.length →
      let q := (onlineStep (padding ++ (schedulerFramePrepassCode padding.length retire replay).map .core)
        n m 0 T ε G false S ω)^[ticks] s
      q = {s with machine := q.machine, work := s.work+ticks} ∧ q.machine.halted = false),
    SchedulerCalibrationFrame s.machine ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).machine) := by sorry

end AdaptiveRefresh.Main.Reduction
