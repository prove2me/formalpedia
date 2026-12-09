-- Prove2me | Theorems.hex_fa.hex_94.Thm_DynApproxIdx_Main_native_fifo_physical_coin_history
-- name    : DynApproxIdx.Main.native_fifo_physical_coin_history
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:22:12.05672+00:00
-- url     : https://prove2.me/theorems/fa94dd09-1472-539c-a13f-9110a9e28327
-- title:
--   The lane and occurrence number of every physical coin in the replay supervisor
-- statement:
--   Run a banked machine on the external operations through a fixed prefix, and label each physical coin by its chronological operation and its instruction address. Let $H_t$ be the list of labels of all coin instructions strictly before physical tick $t$, including ticks that deliver input to a blocked read. Starting with an empty coin cursor, the cursor at $t$ is $|H_t|$, and each virtual lane counter is exactly the multiplicity of that label in $H_t$. For any physical and virtual tapes that agree on requested addresses, a coin of label $b$ reads the virtual word at the pair $(b,\operatorname{count}_b(H_t))$ and resumes at precisely the next physical state. The next-request oracle is empty at this prefix if and only if the physical machine executes no further coin.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Pathwise coin routing for the concrete finite supervisor in the reduction to scheduled replay.

import Definitions.hex_25.hex_9a.Def_DynApproxIdx_Main_NativeReplayTrace

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO

theorem native_fifo_physical_coin_history (scan : OracleScanSpec) {w : ℕ} (L : BankProgram)
    (ops : List (List ℕ)) (last : ℕ) (tag : ℕ→ℕ→ℕ) (s : HostCursor w) (start : s.machine.cpu.coinPos=0)
    (ω v : ℕ→BitVec w) (pairing : DemandMatches (pairedLaneDemand (hostOracle L ops last tag) s) ω v) :
    let ask:=hostOracle (w:=w) L ops last tag;let tick:=hostTick L ops last ω;let host:=fun t=>tick^[t] s;
    let label:=fun t=>tag (host t).operation (host t).machine.cpu.pc;
    let history:=fun t=>((List.range t).filter fun i=>coinHere L (host i)).map label;
    ∀ t, let H:=history t;let z:=virtualLanes ask s v H.length;
      (host t).machine.cpu.coinPos=H.length ∧ (∀ b,z.seen b=H.count b) ∧
      (ask z.state=none ↔ ∀ (m : ℕ), t ≤ m → coinHere L (host m)=false) ∧
      (coinHere L (host t)=true → ∃ q, ask z.state=some q ∧ q.lane=label t ∧
        ω (host t).machine.cpu.coinPos=v (Nat.pair (label t) (H.count (label t))) ∧
        q.resume (ω (host t).machine.cpu.coinPos)=host (t+1)) := by sorry

end DynApproxIdx.Main
