-- Prove2me | Theorems.hex_fe.hex_d3.Thm_DynApproxIdx_Main_native_fifo_round_credit
-- name    : DynApproxIdx.Main.native_fifo_round_credit
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:37:01.587387+00:00
-- url     : https://prove2.me/theorems/fed390c7-a8ba-5c3e-9ebe-790899745257
-- title:
--   The live-job return grants the precise phase-dependent service credit
-- statement:
--   At a regular live-job return, at most ten native ticks capture the updated text length and set the service register to the online replay controller's quota. A ready background initializer bypasses source execution and reaches service in at most three ticks. Both paths preserve the sparse banks and coin and external I/O positions, with no transient increase in occupied cells.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Delayed FIFO service during each external replay round.

import Definitions.hex_5f.hex_8e.Def_DynApproxIdx_Main_NativeInitDispatch

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

theorem native_fifo_round_credit (linked : LinkedProgramSpec) (R : Program) (cap slice w : ℕ) (ω : ℕ→BitVec w) :
    let L:=program R cap slice;let loc:=address R cap slice
    (∀ (u : BankConfig w) (s : ReplayController),u.cpu.pc=loc .liveDone → u.cpu.mem Reg.booting=0 →
      u.cpu.mem Reg.one=1 → u.cpu.mem Reg.zero=0 → u.cpu.mem Reg.rounds=BitVec.ofNat w (phaseLength s.baseSize) →
      u.cpu.mem Reg.age=BitVec.ofNat w s.age → u.cpu.mem Reg.cap=BitVec.ofNat w cap →
      max (phaseLength s.baseSize) (2*(s.age+1))<2^(w-1) →
      ∃ t≤10,let d:=bankRun L ω u t;d.cpu.pc=loc .workSlice ∧ d.cpu.mem Reg.newLength=u.cpu.mem 3 ∧
        d.cpu.mem Reg.service=BitVec.ofNat w (s.quota cap) ∧ (∀ r,r∉([24,35,109]:List ℕ) → d.cpu.mem r=u.cpu.mem r) ∧
        d.cells=u.cells ∧ d.cpu.input=u.cpu.input ∧ d.cpu.output=u.cpu.output ∧ d.cpu.coinPos=u.cpu.coinPos ∧
        ∀j≤t,(bankRun L ω u j).cells.support.card≤u.cells.support.card) ∧
    (∀u:BankConfig w,u.cpu.pc=loc .initSlice → u.cpu.mem Reg.initReady=1 → u.cpu.mem Reg.one=1 → 2<2^(w-1) →
      ∃ t≤3,let d:=bankRun L ω u t;d.cpu.pc=loc .serve ∧ (∀r≠Reg.tmp,d.cpu.mem r=u.cpu.mem r) ∧ d.cells=u.cells ∧
        d.cpu.input=u.cpu.input ∧ d.cpu.output=u.cpu.output ∧ d.cpu.coinPos=u.cpu.coinPos ∧ ∀j≤t,(bankRun L ω u j).cells.support.card≤u.cells.support.card) := by sorry
end DynApproxIdx.Main
