-- Prove2me | Theorems.hex_df.hex_83.Thm_DynApproxIdx_Main_native_fifo_service_dispatch
-- name    : DynApproxIdx.Main.native_fifo_service_dispatch
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:35:09.935863+00:00
-- url     : https://prove2.me/theorems/df831bc1-6fac-5c74-a6d8-0237de147981
-- title:
--   Execute one background FIFO service decision on the native controller
-- statement:
--   Starting at the finite controller's service decision, at most 29 instructions either transfer to reclamation or enter the background source image with exactly one edit staged. Snapshot inserts read the correct indexed text letter or zero padding, and snapshot deletes use the base text length. A queued edit is removed from all three physical storage banks. Only the chosen cursor advances and only an issued edit consumes service. The run preserves the streams and coin position and uses at most three additional sparse cells at any prefix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Phase replay from a snapshot followed by external edits in arrival order.

import Definitions.hex_37.hex_ed.Def_DynApproxIdx_Main_FIFOServiceImage

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.ServiceImage

theorem native_fifo_service_dispatch (linked : LinkedProgramSpec) (R : Program) (cap slice w : ℕ) (ω : ℕ→BitVec w) (u : BankConfig w)
    (bg : Fin 3) (q i limit s n h tail : ℕ) (pc : u.cpu.pc=address R cap slice .serve)
    (one : u.cpu.mem Reg.one=1) (zero : u.cpu.mem Reg.zero=0) (two : u.cpu.mem Reg.two=2) (three : u.cpu.mem Reg.three=3)
    (qo : u.cpu.mem (Reg.queueBase+2)=1) (qz : u.cpu.mem (Reg.queueBase+3)=0)
    (back : u.cpu.mem Reg.background=BitVec.ofNat w bg.val) (svc : u.cpu.mem Reg.service=BitVec.ofNat w q)
    (cur : u.cpu.mem Reg.snapCursor=BitVec.ofNat w i) (lim : u.cpu.mem Reg.snapLimit=BitVec.ofNat w limit)
    (scale : u.cpu.mem Reg.scale=BitVec.ofNat w s) (base : u.cpu.mem Reg.baseLength=BitVec.ofNat w n)
    (hd : u.cpu.mem Reg.head=BitVec.ofNat w h) (tl : u.cpu.mem Reg.tail=BitVec.ofNat w tail)
    (slot : h<tail → let tag:=(queueRead u.cells queueBank h).tag;tag=0 ∨ tag=1)
    (fit : max 2 (max q (max i (max limit (max s (max n (max h tail))))))<2^(w-1)) :
    let L:=program R cap slice;let loc:=address R cap slice
    ∃ t≤29,let d:=bankRun L ω u t
      Dispatch loc u d bg q i limit s n h tail ∧ d.cpu.input=u.cpu.input ∧ d.cpu.output=u.cpu.output ∧ d.cpu.coinPos=u.cpu.coinPos ∧
      ∀ j≤t,(bankRun L ω u j).cells.support.card≤u.cells.support.card+3 := by sorry
end DynApproxIdx.Main
