-- Prove2me | Theorems.hex_eb.hex_e9.Thm_DynApproxIdx_Main_native_fifo_starts_snapshot_history
-- name    : DynApproxIdx.Main.native_fifo_starts_snapshot_history
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:16:09.229588+00:00
-- url     : https://prove2.me/theorems/ebe91d2b-cc68-5e88-bc0b-fd36b9b2066c
-- title:
--   A physical phase launch determines its entire worker history
-- statement:
--   A physical worker starts with a first completing uninterrupted reconstruction run. The actual saved PC, full sparse bank outside the open log, and empty open array agree at age zero. Every ideal intermediate state has bounded resident space determined entirely by the launch text and frozen edits.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Physical and semantic phase invariant in Appendix A.

import Definitions.hex_88.hex_b1.Def_DynApproxIdx_Main_NativeSnapshotHistory

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO NativeFIFO.SnapshotArenas

theorem native_fifo_starts_snapshot_history (worker : FrozenSnapshotSpec) (R : Program) (k w : ℕ) (σ : List Op) (wide:12*widthReq k σ ≤ w)
    (swapped : Bool) (old now : ℕ) (f : FrozenTask) (current:2 ≤ now) (drift:old ≤ now+phaseLength old)
    (before:f.base.length ≤ old) (arrivals:f.logRev.length ≤ phaseLength old) (oldFit:old ≤ maxLen k σ) (nowFit:now ≤ maxLen k σ) (c : BankConfig w) :
    let a:=physical w swapped;let st:=workerView c 0
    Seed a st f.base f.logRev.reverse → Frozen a st f.base f.logRev.reverse → EditArray st a.active a.size f.view.length [] → Confined a st →
    Pointers a c.cpu.mem → c.cpu.mem Reg.workQuota=BitVec.ofNat w (History.quota now) → c.cpu.mem Reg.workReady=0 →
    SourcePCMarks c (workerMarks R) seededSnapshot.length 0 →
    ∃ h : History w,h.swapped=swapped ∧ h.previousScale=old ∧ h.origin=st ∧ h.Launch k σ f now ∧ h.AtAge R now 0 f [] c := by sorry

end DynApproxIdx.Main
