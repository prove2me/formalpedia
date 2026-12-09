-- Prove2me | Theorems.hex_f8.hex_d5.Thm_DynApproxIdx_Main_native_fifo_initialization_tape_prefix
-- name    : DynApproxIdx.Main.native_fifo_initialization_tape_prefix
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:35:16.859715+00:00
-- url     : https://prove2.me/theorems/f8d54a48-8f0b-551c-a680-c13772b74461
-- title:
--   A suspended initializer draws exactly the indicated prefix of its virtual source tape
-- statement:
--   For every initializer instruction reached within its available quota, or while service is active, the physical random words agree with the canonical background lane. The canonical counter of that lane advances exactly by the source draws, and the counters of all other lanes are preserved. Only current coin instructions at reached source images require a routing premise, supplied by the native matched-coin lemma.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Chronological source-coin coupling across interrupted background initializations.

import Definitions.hex_5f.hex_8e.Def_DynApproxIdx_Main_NativeInitDispatch

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

theorem native_fifo_initialization_tape_prefix (core : StreamingJobStepSpec) (linked : LinkedProgramSpec) (R : Program) (cap slice k : ℕ) (σ : List Op) (last op w : ℕ) (ω v : ℕ→BitVec w) :
    let L:=program R cap slice;let loc:=address R cap slice;let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v r).seen
    let tick:=hostTick L (σ.map Op.words) last ω;let reach:=fun c:BankConfig w=>∃ t,tick^[t] (initialCursor w k)=⟨op,c⟩
    let id:=(backgroundScript k σ op).tag;let η:=laneWords id v
    ∀ (u : BankConfig w) (s : Config w) (q service : ℕ) (bg : Fin 3),reach u → u.cpu.pc=loc .initSlice →
    u.cpu.mem Reg.one=1 → u.cpu.mem Reg.zero=0 → u.cpu.input=[] → u.cpu.mem Reg.initReady=0 →
    u.cpu.mem Reg.initQuota=BitVec.ofNat w q → u.cpu.mem Reg.service=BitVec.ofNat w service → u.cpu.mem Reg.background=BitVec.ofNat w bg.val →
    max 6 (max q service)<2^(w-1) → InitDispatch.Saved u s.input → SourcePCMarks u (sourceMarks R bg) R.length s.pc →
    (∀ a,u.cells (bg.val,a)=s.mem a) → seen u.cpu.coinPos id=s.coinPos →
    (∀ (c : BankConfig w) (y : Config w) (h : List ℕ),reach c → c.cpu.pc=loc (.initImage bg) → c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 → c.cpu.input=[] →
      SourcePCMarks c (sourceMarks R bg) R.length y.pc → JobInput c y h → (∀a,c.cells (bg.val,a)=y.mem a) → seen c.cpu.coinPos id=y.coinPos →
      ∀dst,R[y.pc]?=some (.coin dst) → ω c.cpu.coinPos=η y.coinPos ∧ seen (c.cpu.coinPos+1)=Function.update (seen c.cpu.coinPos) id (y.coinPos+1)) →
    ∀ n,n≤q ∨ 0<service → (∀i<n,jobRunning R (run R η s i)) → let y:=run R η s n;let pos:=u.cpu.coinPos+(y.coinPos-s.coinPos)
      (∀i<n,∀dst,let x:=run R η s i;R[x.pc]?=some (.coin dst) → ω (u.cpu.coinPos+(x.coinPos-s.coinPos))=η x.coinPos) ∧
      seen pos id=y.coinPos ∧ ∀ j≠id,seen pos j=seen u.cpu.coinPos j := by sorry
end DynApproxIdx.Main
