-- Prove2me | Theorems.hex_ec.hex_f6.Thm_DynApproxIdx_Main_native_fifo_source_job_progress
-- name    : DynApproxIdx.Main.native_fifo_source_job_progress
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:23:09.090602+00:00
-- url     : https://prove2.me/theorems/ecf6c27a-40d2-5138-94e1-c66add0e074b
-- title:
--   Finite returns and divergence of the native live and FIFO background images
-- statement:
--   Consider any of the three source banks in the concrete two-phase supervisor, running either an externally visible live job or a hidden background edit. Suppose the selected source words agree at executed coin instructions and that the source memory and pending header are correctly represented. If the source first reaches its empty-input read after $n$ instructions, the native machine reaches the correct scheduler continuation within $(n+1)(|R|+25)$ ticks. The theorem identifies the output, input, coins, active program counter, every bank, and a source-state space witness at every physical prefix. If the source never reaches its empty-input read, the native machine never signals external completion, including the cases of a halted or out-of-range source.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Pathwise live and background source-job simulation under both terminating and divergent execution.

import Definitions.hex_c3.hex_23.Def_DynApproxIdx_Main_NativeFIFOController

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO

theorem native_fifo_source_job_progress (linked : LinkedProgramSpec) (oneStep : StreamingJobStepSpec)
    (jobs : StreamingJobRunSpec) (R : Program) (cap slice : ℕ) (b : Fin 3) (live : Bool) :
    let L:=program R cap slice;let loc:=address R cap slice;
    let entry:=loc (if live then .liveImage b else .jobImage b);let done:=loc (if live then .liveDone else .serve);
    ∀ (w : ℕ) (ω η : ℕ→BitVec w) (c : BankConfig w) (s : Config w) (header : List ℕ),
      5 < 2^(w-1) → c.cpu.input.length+1 < 2^(w-1) → c.cpu.pc=entry → c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 →
      SourcePCMarks c (sourceMarks R b) R.length s.pc → JobInput c s header → (∀ a,c.cells (b.val,a)=s.mem a) →
      (∀ i z,R[(run R η s i).pc]?=some (.coin z) → ω (c.cpu.coinPos+((run R η s i).coinPos-s.coinPos))=η (run R η s i).coinPos) →
      (∀ n, IsCompleted R (run R η s n) → (∀ i < n,¬IsCompleted R (run R η s i)) →
        let v:=run R η s n;
        ∃ t, n ≤ t ∧ t ≤ (n+1)*(R.length+25) ∧ let d:=bankRun L ω c t;
          d.cpu.pc=done ∧ d.cpu.input=[] ∧ d.cpu.output=c.cpu.output++(if live then v.output.drop s.output.length else []) ∧
          d.cpu.coinPos=c.cpu.coinPos+(v.coinPos-s.coinPos) ∧ SourcePCMarks d (sourceMarks R b) R.length v.pc ∧
          (∀ a,d.cells (b.val,a)=v.mem a) ∧ (∀ b'≠b.val,∀ a,d.cells (b',a)=c.cells (b',a)) ∧
          (∀ (i : ℕ), 2 ≤ i → (i < 16 ∨ 22 ≤ i) → (i < sourceMarks R b ∨ sourceMarks R b+R.length ≤ i) → d.cpu.mem i=c.cpu.mem i) ∧
          ∀ j ≤ t, ¬BankCompleted L (bankRun L ω c j) ∧ ∃ i ≤ n, ((bankRun L ω c j).cells.support.card:ℕ∞) ≤ (otherBankCells c b.val:ℕ∞)+usedCells (run R η s i)+1) ∧
      ((∀ n,¬IsCompleted R (run R η s n)) → ∀ t,¬BankCompleted L (bankRun L ω c t)) := by sorry

end DynApproxIdx.Main
