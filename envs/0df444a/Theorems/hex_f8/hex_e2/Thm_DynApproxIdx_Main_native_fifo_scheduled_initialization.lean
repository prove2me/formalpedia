-- Prove2me | Theorems.hex_f8.hex_e2.Thm_DynApproxIdx_Main_native_fifo_scheduled_initialization
-- name    : DynApproxIdx.Main.native_fifo_scheduled_initialization
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:41:00.016335+00:00
-- url     : https://prove2.me/theorems/f8e2a84c-4730-504a-8b89-1b46f32c2a3c
-- title:
--   The physical initializer attains its half-phase deadline on the matched tape
-- statement:
--   In each pending background initialization round, the actual native source interpreter resumes at the position prescribed by the phase age, stays within its fixed tick allowance, and returns with the correct tape cursor, source memory, registers and pending input. The first positive service interval enters the service loop with the source ready. Every prefix is charged to its actual virtual source configuration and the unchanged other banks.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Incremental initialization during the first half of a replay phase.

import Definitions.hex_8a.hex_34.Def_DynApproxIdx_Main_PhaseSlicing
import Definitions.hex_5f.hex_8e.Def_DynApproxIdx_Main_NativeInitDispatch

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

theorem native_fifo_scheduled_initialization (core : StreamingJobStepSpec) (linked : LinkedProgramSpec) (scan : OracleScanSpec)
    (R : Program) (K : ℝ) (cap k : ℕ) (flush : Flushes cap) (ctl : ReplayController) (scale : 2≤ctl.baseSize)
    (σ : List Op) (last op w : ℕ) (ω v : ℕ→BitVec w) :
    let q:=initialSteps K;let L:=program R cap q;let loc:=address R cap q
    let ask:=oracle R cap q k σ last w;let init:=initialCursor w k;let seen:=fun r=>(virtualLanes ask init v r).seen
    let tick:=hostTick L (σ.map Op.words) last ω;let id:=(backgroundScript k σ op).tag;let η:=laneWords id v
    let a:=ctl.age;let first:=(phaseLength ctl.baseSize+1)/2;let svc:=ctl.quota cap;let x:=initConfig w [k,ctl.baseSize]
    DemandMatches (pairedLaneDemand ask init) ω v → ∀ (τ : List Op) (V : ℝ),SourceJobTimes R η k ctl.baseSize τ (K*ctl.baseSize) V →
    ∃ N,N≤first*q ∧ ∀ (u : BankConfig w) (bg : Fin 3),
      let n:=PhaseSlicing.remaining first q N a;let s:=run R η x (N-n)
      let n':=PhaseSlicing.remaining first q N (a+1);let y:=run R η x (N-n')
      let done:=PhaseSlicing.ready first q N (a+1)
      (∃ h,tick^[h] init=⟨op,u⟩) → u.cpu.pc=loc .initSlice → u.cpu.mem Reg.one=1 → u.cpu.mem Reg.zero=0 → u.cpu.input=[] →
      PhaseSlicing.ready first q N a=false → u.cpu.mem Reg.initReady=0 →
      u.cpu.mem Reg.initQuota=BitVec.ofNat w q → u.cpu.mem Reg.service=BitVec.ofNat w svc → u.cpu.mem Reg.background=BitVec.ofNat w bg.val →
      max 6 (max q svc)<2^(w-1) → InitDispatch.Saved u s.input → SourcePCMarks u (sourceMarks R bg) R.length s.pc →
      (∀j,u.cells (bg.val,j)=s.mem j) → seen u.cpu.coinPos id=s.coinPos →
      ∃ t,n-n'≤t ∧ t≤(q+1)*(R.length+48) ∧ let d:=bankRun L ω u t
        d.cpu.pc=loc (if done then .serve else .sweep) ∧ d.cpu.mem Reg.initReady=(if done then 1 else 0) ∧
        (done=false → InitDispatch.Saved d y.input) ∧ SourcePCMarks d (sourceMarks R bg) R.length y.pc ∧
        (∀j,d.cells (bg.val,j)=y.mem j) ∧ (∀ b≠bg.val,∀j,d.cells (b,j)=u.cells (b,j)) ∧
        (∀ r,2≤r → (r<16 ∨ 22≤r) → r∉([24,103,104,105,106,107,108]:List ℕ) →
          (r<sourceMarks R bg ∨ sourceMarks R bg+R.length≤r) → d.cpu.mem r=u.cpu.mem r) ∧
        d.cpu.input=[] ∧ d.cpu.output=u.cpu.output ∧ d.cpu.coinPos=u.cpu.coinPos+(y.coinPos-s.coinPos) ∧
        seen d.cpu.coinPos id=y.coinPos ∧ (∀ j≠id,seen d.cpu.coinPos j=seen u.cpu.coinPos j) ∧
        ∀j≤t,¬BankCompleted L (bankRun L ω u j) ∧ ∃ i≤n-n',((bankRun L ω u j).cells.support.card:ℕ∞)≤
          (otherBankCells u bg.val:ℕ∞)+usedCells (run R η s i)+1 := by sorry
end DynApproxIdx.Main
