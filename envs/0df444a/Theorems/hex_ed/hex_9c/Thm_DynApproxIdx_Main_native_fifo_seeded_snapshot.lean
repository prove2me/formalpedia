-- Prove2me | Theorems.hex_ed.hex_9c.Thm_DynApproxIdx_Main_native_fifo_seeded_snapshot
-- name    : DynApproxIdx.Main.native_fifo_seeded_snapshot
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:21:49.483483+00:00
-- url     : https://prove2.me/theorems/ed9c4cc6-8c32-564b-9874-b63bf661a6ef
-- title:
--   Padding and service deadline for the actual FIFO snapshot coroutine
-- statement:
--   The frozen snapshot worker used by the FIFO supervisor receives the chronological encoded edits and an otherwise empty arena. It pads the array with identity records, completes the balanced reduction, and blocks at its final read by the first nonzero replay quota. At every earlier step it can advance and preserves the input, output and coin streams. The old text and both work arenas are physically cleared. The peak extra occupancy is linear in the number of padded leaves and the length of the old text.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Actual seeded coroutine in the explicit finite FIFO supervisor for two-phase replay.

import Definitions.hex_c3.hex_23.Def_DynApproxIdx_Main_NativeFIFOController

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO

theorem native_fifo_seeded_snapshot (worker : FrozenSnapshotSpec)
    (old now : ℕ) (T : List ℕ) (edits : List Op) (current : 2 ≤ now)
    (drift : old ≤ now+phaseLength old) (before : T.length ≤ old) (arrivals : edits.length ≤ phaseLength old) :
    let m:=2^Nat.clog 2 edits.length; let resultText:=edits.foldl (fun x o=>o.apply x) T;
    ∀ (w : ℕ) (η : ℕ→BitVec w) (c : Config w) (a b previous result size : ℕ),
      c.pc=0 → c.input=[] → c.mem 20=BitVec.ofNat w 7 → c.mem 21=BitVec.ofNat w (7*m) →
      c.mem 22=BitVec.ofNat w a → c.mem 23=BitVec.ofNat w b →
      c.mem 25=BitVec.ofNat w previous → c.mem 26=BitVec.ofNat w result →
      c.mem 27=BitVec.ofNat w (a+7*edits.length) → c.mem 28=BitVec.ofNat w (m-edits.length) →
      c.mem 29=BitVec.ofNat w resultText.length → c.mem 30=BitVec.ofNat w 5 →
      31 ≤ a → 31 ≤ b → 31 ≤ previous → 31 ≤ result → 7*m ≤ size → 1+2*T.length ≤ size →
      a+size+4 < 2^(w-1) → b+size+4 < 2^(w-1) → previous+size+4 < 2^(w-1) → result+2*size+4 < 2^(w-1) →
      scanApart a size b size → scanApart previous size a size → scanApart previous size b size →
      scanApart a size result (2*size) → scanApart b size result (2*size) → scanApart previous size result (2*size) →
      ScanLayer c a 7 (TextScan.editPlans T.length edits) → ZeroRange c (a+7*edits.length) (size-7*edits.length) →
      ZeroRange c b size → ScanSlot c previous size (T.map TextScan.emit) → ZeroRange c result (2*size) →
      ∃ steps, steps ≤ ((phaseLength now+1)/2)*(131072*(1+Nat.clog 2 now)) ∧
        (∀ j < steps, jobRunning seededSnapshot (run seededSnapshot η c j)) ∧
        let d:=run seededSnapshot η c steps;
        d.pc=280 ∧ IsCompleted seededSnapshot d ∧ ScanSlot d result (2*size) (resultText.map TextScan.emit) ∧
        ZeroRange d previous size ∧ ZeroRange d a size ∧ ZeroRange d b size ∧
        (∀ i≥31, ¬inSpan previous size i → ¬inSpan a size i → ¬inSpan b size i → ¬inSpan result (2*size) i → d.mem i=c.mem i) ∧
        ∀ j ≤ steps, let z:=run seededSnapshot η c j;
          z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
          usedCells z≤usedCells c+(115+45*m+2*T.length : ℕ) := by sorry

end DynApproxIdx.Main
