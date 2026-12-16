-- Prove2me | Theorems.hex_f3.hex_c1.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_storage_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_initial_storage_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T11:42:33.409234+00:00
-- url     : https://prove2.me/theorems/f3c14612-aee9-55b4-a45a-07b4dcbddf41
-- title:
--   The first-report scan updates only the intended incarnation directory and deletion flags
-- statement:
--   Look up or write the current creation stamp for a key, and record each deletion in its incarnation's scratch cells while preserving the report and other required state.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialDirectory from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialDirectoryWrite initialDirectoryValue from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialErase from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

theorem scheduler_initial_storage_specifications :
  (∀ (P pre post : OnlineProgram) (store : Bool) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre (initialDirectory store) post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let ticks := 4*s.machine.nr 2+12
    let address := contextAddress (s.machine.nr 2) (s.machine.nr 52) (s.machine.nr 56+s.machine.nr 27)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = pre.length+(initialDirectory store).length ∧ t.machine.halted = false ∧
      t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧
      t.machine.nr 48 = s.machine.nr 1 ∧ t.machine.nr 8 = 0 ∧
      t.machine.nr 7 = (if store then s.machine.nr 7 else s.machine.nm address) ∧
      t.machine.nm = (if store then Function.update s.machine.nm address (s.machine.nr 7) else s.machine.nm) ∧
      t.machine.rm = s.machine.rm ∧
      (∀ j, 9 ≤ j → j ≠ 48 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (create : Bool)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(initialDirectoryWrite pre.length create).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let address := contextAddress (s.machine.nr 2) (s.machine.nr 52) (s.machine.nr 56+s.machine.nr 27)
    let ticks := (initialDirectoryValue create).length+4*s.machine.nr 2+12
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = pre.length+(initialDirectoryWrite pre.length create).length ∧ t.machine.halted = false ∧
      t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nr 8 = 0 ∧
      t.machine.nm = Function.update s.machine.nm address (if create then s.machine.nr 53 else 0) ∧
      t.machine.rm = s.machine.rm ∧ (∀ j, 9 ≤ j → j ≠ 48 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(initialErase pre.length again).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let bits := s.machine.nr 2
    let floor := s.machine.nr 56
    let slot := s.machine.nm (contextAddress bits (s.machine.nr 52) (floor+s.machine.nr 27))
    let mark := contextAddress bits slot (floor+s.machine.nr 15)
    let ticks := 8*bits+24
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = again ∧ t.machine.halted = false ∧
      t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = bits ∧
      t.machine.nm = Function.update s.machine.nm mark 1 ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, 9 ≤ j → j ≠ 48 → t.machine.nr j = s.machine.nr j)) := by sorry

end AdaptiveRefresh.Main.Reduction
