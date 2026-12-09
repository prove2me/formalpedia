-- Prove2me | Theorems.hex_e3.hex_1c.Thm_DynApproxIdx_Main_native_fifo_charged_service_to_next_input
-- name    : DynApproxIdx.Main.native_fifo_charged_service_to_next_input
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:33:37.748407+00:00
-- url     : https://prove2.me/theorems/e31c46bb-22c1-5b15-b215-64bc6274a884
-- title:
--   Complete the physical service, retirement and rotation half of a replay round
-- statement:
--   From the actual post-initialization boundary, the native program executes its scheduled background edits, reclaims exactly the prescribed number of retired words, and reaches the very next external input. The three stage durations satisfy their separate bounds even on a phase switch. At every tick the live and background source budgets appear once each, together with the unswept retired words and 610 times one plus the current size.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Online execution of a live operation in phase replay.

import Definitions.hex_a5.hex_ed.Def_DynApproxIdx_Main_NativeOperationServiceBoundary
import Definitions.hex_19.hex_9f.Def_DynApproxIdx_Main_NativeBatchLane

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.SnapshotArenas

theorem native_fifo_charged_service_to_next_input (core:StreamingJobStepSpec) (jobs:StreamingJobRunSpec) (linked:LinkedProgramSpec) (scan:OracleScanSpec)
    (rel:BankRegLinkSpec) (retire:RetirementBankSpec) (clk:PhaseClockSpec) (R:Program) (cap slice k:ℕ) (flush:Flushes cap) (hk:1≤k) (σ:List Op) (valid:ValidSeq σ) (last i:ℕ)
    (o:Op) (got:σ[i]?=some o) {w:ℕ} (width:cap+2*maxLen k σ+20<2^(w-1)) (ω v:ℕ→BitVec w)
    (st c:BankConfig w) (before:ℕ) (K V S T:ℝ) :
    let op:=i+1;let L:=program R cap slice;let loc:=address R cap slice;let A:=liveScript k σ op;let B:=backgroundScript k σ op
    let init:=initialCursor w k
    let reach:=fun d:BankConfig w=>∃r,(hostTick L (σ.map Op.words) last ω)^[r] init=⟨op,d⟩
    let p:=onlineReplay k cap σ i;let ctl:=p.1;let size:=prefixSize k σ B.start;let liveSize:=prefixSize k σ A.start
    let η:=laneWords B.tag v
    let ar:=releasedEdit (some o)
    let m:=retiredCells L ω k σ B.start;let old:=m-sweptSlots m (phaseLength ctl.baseSize) ctl.age
    DemandMatches (demand R cap slice k σ last w) ω v → bankStart L ω [k] (σ.map Op.words) op=some st →
    bankRun L ω st before=c → reach c → ServiceBoundary R cap slice k σ last i ω v o c →
    m+1<2^(w-1) → SourceJobTimes R η k size B.history (K*size) V → SourceJobCells R η k size B.history T →
    SourceJobCells R (laneWords A.tag v) k liveSize A.history S →
    let work:=sweptSlots m (phaseLength ctl.baseSize) (ctl.age+1)-sweptSlots m (phaseLength ctl.baseSize) ctl.age
    let logs:=(ctl.logRev.reverse++ar).length;let sz:=max (TextScan.nextLength ctl.textLength o) (2^k)
    ∃ a b l,a≤(29+(⌊V⌋₊+1)*(R.length+25))*cap+29 ∧ b≤6*work+33 ∧ l≤400+R.length+5*(Nat.clog 2 logs+Nat.clog 2 sz) ∧
      let x:=bankRun L ω c a;let sw:=bankRun L ω c (a+b);let endState:=bankRun L ω c (a+b+l)
      x.cpu.pc=loc .sweep ∧ NativeClockHeader sw (ctl.advance k cap o) ∧
      (bankKeys sw ctl.roles.retired.val).card=m-sweptSlots m (phaseLength ctl.baseSize) (ctl.age+1) ∧
      sw.cells.support.card+work=x.cells.support.card ∧ endState.cpu.pc=loc .waitInput ∧
      bankComplete L ω c=some endState ∧ BankCompleted L endState ∧
      endState.cpu.output=c.cpu.output ∧ endState.cpu.input=[] ∧
      (∀j≤a+b+l,(bankRun L ω c j).cells.support.card≤610*(1+nAt k σ op)+⌊S⌋₊+⌊T⌋₊+old) ∧
      (ctl.switches=false → l=0 ∧ endState=sw) ∧
      (ctl.switches=true → LaunchImage.view endState=LaunchImage.result R true (LaunchImage.view sw) logs sz (ctl.advance k cap o).roles.background (ctl.advance k cap o).roles.retired) := by sorry
end DynApproxIdx.Main
