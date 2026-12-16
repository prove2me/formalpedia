-- Prove2me | Theorems.hex_f9.hex_30.Thm_AdaptiveRefresh_Main_Reduction_scheduler_root_ledger_frame_specification
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_root_ledger_frame_specification
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T11:49:05.955676+00:00
-- url     : https://prove2.me/theorems/f930cb6f-d4aa-569c-9b98-3dc07efcd505
-- title:
--   Root-context updates preserve the live sampler ledger
-- statement:
--   When the relevant banks, metadata and visible output are framed, root activity leaves the sampler slots, paused states, rows and nodes intact and rebases the saved buffers.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_f5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerInvariant

set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_root_ledger_frame_specification :
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (metaReg : t.nr 57 = s.nr 57) (next : t.nr 59 = s.nr 59)
    (visible : readOutput t = readOutput s)
    (coordinator : ∀ i, (∀ k, i ≠ 8*k+5) →
      contextBankView t.nm (s.nr 56) (s.nr 2) 0 i = contextBankView s.nm (s.nr 56) (s.nr 2) 0 i)
    (images : ∀ ctx < 2^s.nr 2, 2 ≤ ctx → ∀ i,
      contextBankView t.nm (s.nr 56) (s.nr 2) ctx i = contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
      contextBankView t.rm (s.nr 56) (s.nr 2) ctx i = contextBankView s.rm (s.nr 56) (s.nr 2) ctx i)
    (metadata : ∀ b ∈ batches, ∀ j : Fin 9,
      t.nm (metadataHead (atContext s (live.slot b.start.key))+j.val) =
        s.nm (metadataHead (atContext s (live.slot b.start.key))+j.val)),
    ∃ restored : SchedulerLiveLedger regs batches t,
      restored.slot = live.slot ∧ restored.paused = live.paused ∧
      restored.rows = live.rows ∧ restored.nodes = live.nodes ∧
      restored.buffers = fun k =>
        { live.buffers k with
          nm := t.nm
          rm := t.rm
          nr := Function.update (live.buffers k).nr 56 (t.nr 56) }) ∧
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (key value : ℕ)
    (nat : t.nm = Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value) (real : t.rm = s.rm)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (next : t.nr 59 = s.nr 59)
    (metadataBase : t.nr 57 = s.nr 57) (room : 3*s.nm 0 < s.nr 56)
    (metadataRoom : ∀ b ∈ batches, metadataHead (atContext s (live.slot b.start.key))+9 ≤ s.nr 56),
    ∃ restored : SchedulerLiveLedger regs batches t,
      restored.slot = live.slot ∧ restored.paused = live.paused ∧
      restored.rows = live.rows ∧ restored.nodes = live.nodes ∧
      restored.buffers =fun k =>
        { live.buffers k with
          nm := t.nm
          rm := t.rm
          nr := Function.update (live.buffers k).nr 56 (t.nr 56) }) ∧
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (nat : t.nm = s.nm) (real : t.rm = s.rm)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (metaReg : t.nr 57 = s.nr 57) (next : t.nr 59 = s.nr 59),
    ∃ restored : SchedulerLiveLedger regs batches t,
      restored.slot = live.slot ∧ restored.paused = live.paused ∧
      restored.rows = live.rows ∧ restored.nodes = live.nodes ∧
      restored.buffers =live.buffers) := by sorry

end AdaptiveRefresh.Main.Reduction
