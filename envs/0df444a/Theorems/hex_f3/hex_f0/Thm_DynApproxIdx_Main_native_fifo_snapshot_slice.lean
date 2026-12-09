-- Prove2me | Theorems.hex_f3.hex_f0.Thm_DynApproxIdx_Main_native_fifo_snapshot_slice
-- name    : DynApproxIdx.Main.native_fifo_snapshot_slice
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:30:54.476733+00:00
-- url     : https://prove2.me/theorems/f3f08c39-53af-5cfa-bb94-faf6c9e6a2d9
-- title:
--   Time-sliced execution of the actual FIFO snapshot image
-- statement:
--   The snapshot branch of the concrete finite supervisor advances the suspended virtual worker by the lesser of its remaining work and its per-round quota before service starts. A service-due round completes the worker. A worker already marked ready is bypassed. The virtual PC and all occupied cells of its dedicated bank agree at the exit; every other bank is preserved. If the worker performs $r$ advancing instructions, the whole slice takes at most $300(r+2)$ banked instructions. Every partial physical footprint is covered by the corresponding virtual footprint, the other banks and one scratch cell.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Concrete scheduled FIFO replay implementation for the two-phase rebuilding lemma.

import Definitions.hex_c3.hex_23.Def_DynApproxIdx_Main_NativeFIFOController

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO

theorem native_fifo_snapshot_slice (linked : LinkedProgramSpec) (core : SourceCoroutineSpec)
    (R : Program) (cap initSteps : ℕ) :
    let L:=program R cap initSteps;let loc:=address R cap initSteps;
    ∀ (w : ℕ) (ω η : ℕ→BitVec w) (c : BankConfig w) (s : Config w) (q service n : ℕ) (ready : Bool),
      c.cpu.pc=loc .workSlice → c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 →
      c.cpu.mem Reg.workReady=(if ready then 1 else 0) → c.cpu.mem Reg.workQuota=BitVec.ofNat w q →
      c.cpu.mem Reg.service=BitVec.ofNat w service → q+service+2 < 2^(w-1) →
      SourcePCMarks c (workerMarks R) seededSnapshot.length s.pc →
      (∀ a,c.cells (snapshotBank,a)=s.mem a) → s.input=[] →
      (∀ i<n,jobRunning seededSnapshot (run seededSnapshot η s i)) → IsCompleted seededSnapshot (run seededSnapshot η s n) →
      let executed:=if ready then 0 else if service=0 then min n q else n;
      let completed:=ready || decide (n<q ∨ service≠0);
      ∃ ticks, ticks ≤ 300*(executed+2) ∧ let d:=bankRun L ω c ticks;let v:=run seededSnapshot η s executed;
        d.cpu.pc=loc .initSlice ∧ d.cpu.mem Reg.workReady=(if completed then 1 else 0) ∧
        SourcePCMarks d (workerMarks R) seededSnapshot.length v.pc ∧
        (∀ a,d.cells (snapshotBank,a)=v.mem a) ∧
        (∀ b≠snapshotBank,∀ a,d.cells (b,a)=c.cells (b,a)) ∧
        (∀ i, 2 ≤ i → i≠Reg.tmp → i≠Reg.remaining → i≠Reg.workReady →
          (i<workerMarks R ∨ workerMarks R+seededSnapshot.length ≤ i) → d.cpu.mem i=c.cpu.mem i) ∧
        d.cpu.input=c.cpu.input ∧ d.cpu.output=c.cpu.output ∧ d.cpu.coinPos=c.cpu.coinPos ∧
        (∀ j ≤ ticks, ¬ BankCompleted L (bankRun L ω c j)) ∧
        ∀ j ≤ ticks, ∃ i ≤ executed, ((bankRun L ω c j).cells.support.card:ℕ∞) ≤
          (otherBankCells c snapshotBank:ℕ∞)+usedCells (run seededSnapshot η s i)+1 := by sorry

end DynApproxIdx.Main
