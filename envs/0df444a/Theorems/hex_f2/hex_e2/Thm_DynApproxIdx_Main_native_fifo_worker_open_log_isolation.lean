-- Prove2me | Theorems.hex_f2.hex_e2.Thm_DynApproxIdx_Main_native_fifo_worker_open_log_isolation
-- name    : DynApproxIdx.Main.native_fifo_worker_open_log_isolation
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:44:38.440277+00:00
-- url     : https://prove2.me/theorems/f2e277c6-909e-55c7-b9d8-6ef5c63118bb
-- title:
--   Editing the open log commutes with every interval of physical snapshot work
-- statement:
--   The running FIFO snapshot scans the immutable text and log while arrivals add new edits to a separate region of the same sparse bank. At any worker tick within the half-phase deadline, arbitrary replacement of the currently open log commutes with any remaining sequence of instructions within that deadline. The resulting full native RAM configurations agree, including program counter, every word, and written addresses. In particular every open-log word remains unchanged during every worker prefix. Both physical layouts satisfy the property throughout a word width adequate for the external stream.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Exact interruption safety under asynchronous arrivals for the native scanner.

import Definitions.hex_1f.hex_da.Def_DynApproxIdx_Main_NativeSnapshotArenas

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO NativeFIFO.SnapshotArenas

theorem native_fifo_worker_open_log_isolation (k w : ℕ) (σ : List Op) (wide:12*widthReq k σ ≤ w) (swapped : Bool)
    (old now : ℕ) (T : List ℕ) (edits : List Op) (current:2 ≤ now) (oldFits:old ≤ maxLen k σ)
    (nowFits:now ≤ maxLen k σ) (arrivals:edits.length ≤ phaseLength old) (η : ℕ→BitVec w) (c : Config w) :
    let a:=physical w swapped;let deadline:=((phaseLength now+1)/2)*(131072*(1+Nat.clog 2 now))
    let patch:=fun (d : Config w) (f : ℕ→BitVec w)=>{d with mem:=fun i=>if inSpan a.active a.size i then f i else d.mem i}
    Seed a c T edits →
    (∀ j n,j+n ≤ deadline → ∀ f : ℕ→BitVec w,
      run seededSnapshot η (patch (run seededSnapshot η c j) f) n=patch (run seededSnapshot η c (j+n)) f) ∧
    ∀ j ≤ deadline,∀ i,inSpan a.active a.size i → (run seededSnapshot η c j).mem i=c.mem i := by sorry

end DynApproxIdx.Main
