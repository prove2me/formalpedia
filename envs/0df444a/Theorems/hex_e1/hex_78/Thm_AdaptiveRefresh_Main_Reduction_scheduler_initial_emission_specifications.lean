-- Prove2me | Theorems.hex_e1.hex_78.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_emission_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_initial_emission_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T13:15:56.024079+00:00
-- url     : https://prove2.me/theorems/e178c368-5ef5-5daa-8959-791c0dfc38c3
-- title:
--   The initial emission scan produces the complete normalized sampler report
-- statement:
--   The scan reaches its continuation within the charged work bound and preserves all natural-memory cells outside the output report.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_99.hex_fa.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitCursor

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1150000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
open private emitInitialBirth from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

theorem scheduler_initial_emission_specifications :
  ∀ (P pre post birthPre birthPost : OnlineProgram)
    (finish childPC bits floor limit n m T : ℕ) (ε : ℝ) (G rows : Graph)
    (S : Strategy) (ω : BucketTape) (book : InitialReportBook) (suffix target : List PieceEdit)
    (s : InteractionState) (stamp : ℕ) (packets : List InitialPacket)
    (parser : P = pre++(schedulerEditDispatchCode pre.length finish pre.length pre.length birthPre.length).map .core++post)
    (birth : P = birthPre++(emitInitialBirth birthPre.length pre.length).map .core++birthPost)
    (space : limit+4 ≤ 2^bits)
    (legal : ∀ key assigned, book.directory key = some assigned → 0 < assigned ∧ assigned ≤ limit)
    (ready : InitialEmitCursor pre.length childPC bits floor limit rows book stamp packets suffix target s),
    ∃ ticks ≤ (suffix.map fun e => (8*bits+60)*pieceEditRecords e).sum+2, ∃ nextStamp nextPackets,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.nr 59 = s.machine.nr 59 ∧ t.machine.rm = s.machine.rm ∧
      (∀ a, (∀ i < 3*rows.length+1, a ≠ initialReportCell bits floor 1 i) → t.machine.nm a = s.machine.nm a) ∧
      InitialEmitCursor finish childPC bits floor limit rows book nextStamp nextPackets [] target t := by sorry

end AdaptiveRefresh.Main.Reduction
