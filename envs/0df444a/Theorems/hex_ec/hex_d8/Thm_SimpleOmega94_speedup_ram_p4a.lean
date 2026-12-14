-- Prove2me | Theorems.hex_ec.hex_d8.Thm_SimpleOmega94_speedup_ram_p4a
-- name    : SimpleOmega94.speedup_ram_p4a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T19:08:54.889281+00:00
-- url     : https://prove2.me/theorems/ecd8dac2-06ea-52b3-8b4f-741285f4e9dc
-- title:
--   Universal Single-Clock Simulator Phase 4a: Cell Header, Packet Sizer, and Bin-Packing Control
-- statement:
--   This theorem constructs and verifies the three deterministic control gadgets forming Phase 4a of the universal single-clock RAM simulator in Section 8 (`SimpleOmega94.single_clock_speedup`):
--
--   1. **Cell-loop header `phase4HeadProg` (length $32$):** Comparing the current cell index `c` against `numCells`:
--      - if `c < numCells`, loads the cell record pointer `cp` into `SBase + 14` and advances to `pc4 + 32` in $15$ deterministic steps;
--      - if `c = numCells` and `slot = curPkts = 0`, jumps directly to Phase 6 (`pc6`) in $19$ steps;
--      - if `c = numCells` and `slot + curPkts > 0`, sets the final-flush flag `isFinal := 1` at `SBase + 19` and jumps to Phase 5 (`pc5`) in $21$ steps.
--   2. **Packet-count sizer `phase4SizeProg` (length $168$):** Scans cell `c`'s `(H3)` record (`nO` original vertices, `nA` auxiliary vertices, `nI` internal bundles, `nT` attachments) and computes its exact packet count
--      $$
--      \mathrm{sz}_c \;=\; \sum_{q=0}^{n_O-1}\!\bigl(1 + 2^{s_{\exp}} \cdot \mathbf{1}[v_q = 0 \wedge x_q 2^{s_{\exp}} < R]\bigr) + n_A + n_I + \sum_{j'=0}^{n_T-1}\!\left(\mathbf{1}[\mathrm{att}_{j',5} = 0] + \mathbf{1}[\mathrm{att}_{j',5} = 1]\,\left\lceil \frac{\mathrm{outerW}(\mathrm{att}_{j',6})}{w} \right\rceil\right)
--      $$
--      into `SBase + 15` in at most $60\,\mathrm{sz}_c + 60\,n_T + 70$ deterministic steps while preserving all memory outside temporary scratchpad slots `SBase + {15, 16, 17, 20}`.
--   3. **Greedy bin-packing controller `phase4BinCheckProg` (length $72$):** Given `curPkts`, `sz_c`, slot capacity `N_pkt`, slot index `slot`, batch size `j`, and chunk length $\ell$:
--      - if `curPkts + sz_c ≤ N_pkt`, proceeds directly to packet emission (`pcBin + 72`) in $15$ steps;
--      - else if `slot + 1 < j`, advances to `(slot + 1, curPkts := 0, chunkBase + ℓ, bitPos := chunkBase + ℓ)` in $46$ steps;
--      - else (`slot + 1 = j`), sets `isFinal := 0` and jumps to Phase 5 (`pc5`) for a mid-batch flush in $29$ steps;
--      - upon returning from Phase 5 at `pcBin + 56`, resets `(slot := 0, curPkts := 0, chunkBase := batchBufBase, bitPos := batchBufBase)` in $16$ steps.
--
--   Together with `speedup_ram_shell`, `speedup_ram_p3`, and `speedup_ram_p4b`, these gadgets implement the exact greedy bin-packing loop of the single-clock simulator.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Section 8 (Step 3c: Simulator Phase 4a — cell header, packet-count sizing, and greedy bin-packing check):**
Constructs the fixed deterministic Phase 4 control gadgets:
1. `phase4HeadProg` (len `32`): branches on `c < numCells` to load `cp`, or on `c = numCells` to final Phase 5 flush / Phase 6;
2. `phase4SizeProg` (len `168`): computes `sz_c = cellPktLen` into `SBase + 15` in `≤ 60 * sz_c + 60 * nT + 70` steps;
3. `phase4BinCheckProg` (len `72`): greedy bin-packing check (`fit` / `nextSlot` / `mid-batch flush` + post-flush return at `+56`). -/
theorem speedup_ram_p4a :
    let progAt : RAMProgram → ℕ → RAMProgram → Prop := fun prog pc₀ sub =>
      ∀ (i : ℕ) (hi : i < sub.length), prog[pc₀ + i]? = some sub[i]
    let detExec : ∀ {w : ℕ}, RAMProgram → ℕ → RAMState w → RAMState w → Prop :=
      fun {w} prog k =>
        Nat.rec (motive := fun _ => RAMState w → RAMState w → Prop)
          (fun s₁ s₂ => s₁ = s₂)
          (fun _ ih s₁ s₂ =>
            s₁.halted = false ∧
            (∀ d, prog[s₁.pc]? ≠ some (.guessBit d)) ∧
            ih (ramStep prog s₁ false).1 s₂) k
    ∃ (phase4HeadProg : ℕ → ℕ → ℕ → RAMProgram)
      (phase4SizeProg : ℕ → RAMProgram)
      (phase4BinCheckProg : ℕ → ℕ → RAMProgram),
      -- Lengths
      (∀ pc4 pc5 pc6, (phase4HeadProg pc4 pc5 pc6).length = 32) ∧
      (∀ pcSize, (phase4SizeProg pcSize).length = 168) ∧
      (∀ pcBin pc5, (phase4BinCheckProg pcBin pc5).length = 72) ∧
      -- (1a) `phase4HeadProg`: `c < numCells`
      (∀ {w : ℕ} {prog : RAMProgram} {pc4 pc5 pc6 SBase c numCells cellRecPtr cp : ℕ},
        progAt prog pc4 (phase4HeadProg pc4 pc5 pc6) →
        SBase + 32 < 2 ^ w → c < numCells → numCells < 2 ^ w → cellRecPtr + numCells < 2 ^ w →
        ∀ (st : RAMState w), st.pc = pc4 → st.halted = false →
          st.regs 7 = BitVec.ofNat w SBase →
          st.mem (SBase + 13) = BitVec.ofNat w c →
          st.mem (SBase + 1) = BitVec.ofNat w numCells →
          st.mem (SBase + 4) = BitVec.ofNat w cellRecPtr →
          st.mem (cellRecPtr + c) = BitVec.ofNat w cp →
          ∃ regs' : Fin 8 → BitVec w, regs' 7 = BitVec.ofNat w SBase ∧
            detExec prog 15 st
              { st with pc := pc4 + 32, regs := regs', mem := Function.update st.mem (SBase + 14) (BitVec.ofNat w cp) }) ∧
      -- (1b) `phase4HeadProg`: `c = numCells`, empty trailing batch
      (∀ {w : ℕ} (_hw : 1 ≤ w) {prog : RAMProgram} {pc4 pc5 pc6 SBase numCells : ℕ},
        progAt prog pc4 (phase4HeadProg pc4 pc5 pc6) →
        SBase + 32 < 2 ^ w → numCells < 2 ^ w →
        ∀ (st : RAMState w), st.pc = pc4 → st.halted = false →
          st.regs 7 = BitVec.ofNat w SBase →
          st.mem (SBase + 13) = BitVec.ofNat w numCells →
          st.mem (SBase + 1) = BitVec.ofNat w numCells →
          st.mem (SBase + 9) = BitVec.ofNat w 0 →
          st.mem (SBase + 10) = BitVec.ofNat w 0 →
          ∃ regs' : Fin 8 → BitVec w, regs' 7 = BitVec.ofNat w SBase ∧
            detExec prog 19 st { st with pc := pc6, regs := regs' }) ∧
      -- (1c) `phase4HeadProg`: `c = numCells`, non-empty trailing batch
      (∀ {w : ℕ} (_hw : 1 ≤ w) {prog : RAMProgram} {pc4 pc5 pc6 SBase numCells slot curPkts : ℕ},
        progAt prog pc4 (phase4HeadProg pc4 pc5 pc6) →
        SBase + 32 < 2 ^ w → numCells < 2 ^ w →
        0 < slot + curPkts → slot + curPkts < 2 ^ w →
        ∀ (st : RAMState w), st.pc = pc4 → st.halted = false →
          st.regs 7 = BitVec.ofNat w SBase →
          st.mem (SBase + 13) = BitVec.ofNat w numCells →
          st.mem (SBase + 1) = BitVec.ofNat w numCells →
          st.mem (SBase + 9) = BitVec.ofNat w slot →
          st.mem (SBase + 10) = BitVec.ofNat w curPkts →
          ∃ regs' : Fin 8 → BitVec w, regs' 7 = BitVec.ofNat w SBase ∧
            detExec prog 21 st
              { st with pc := pc5, regs := regs', mem := Function.update st.mem (SBase + 19) (BitVec.ofNat w 1) }) ∧
      -- (2) `phase4SizeProg`: computes `sz_c` into `SBase + 15`
      (∀ {w : ℕ} (_hw : 4 ≤ w) {prog : RAMProgram}
        {pcSize SBase memBound s_exp ν R outerWPtr numOuter cp nO nA nI nT : ℕ},
        s_exp < ν → ν < w →
        ∀ (outerW : Fin numOuter → ℕ)
          (origV origX : Fin nO → ℕ),
          (∀ q : Fin nO, origV q < 2 ^ w) → (∀ q : Fin nO, origX q < 2 ^ (ν - s_exp)) →
          ∀ (attF5 attF6 : Fin nT → ℕ),
            (∀ j' : Fin nT, attF5 j' ≤ 1) → (∀ j' : Fin nT, attF5 j' = 1 → attF6 j' < numOuter) →
            progAt prog pcSize (phase4SizeProg pcSize) →
            memBound + 19 ≤ SBase → outerWPtr + numOuter ≤ memBound →
            cp + 4 + 2 * nO + nA + nI + 7 * nT ≤ memBound →
            SBase + 32 < 2 ^ w → (∀ b : Fin numOuter, outerW b < 2 ^ w) →
            ∀ (st : RAMState w), st.pc = pcSize → st.halted = false →
              st.regs 7 = BitVec.ofNat w SBase →
              st.mem SBase = BitVec.ofNat w memBound →
              st.mem (SBase + 3) = BitVec.ofNat w outerWPtr →
              st.mem (SBase + 14) = BitVec.ofNat w cp →
              st.mem (memBound + 4) = BitVec.ofNat w s_exp →
              st.mem (memBound + 5) = BitVec.ofNat w (2 ^ s_exp) →
              st.mem (memBound + 6) = BitVec.ofNat w (min R (2 ^ ν)) →
              st.mem (memBound + 7) = BitVec.ofNat w w →
              st.mem (cp + 0) = BitVec.ofNat w nO →
              st.mem (cp + 1) = BitVec.ofNat w nA →
              st.mem (cp + 2) = BitVec.ofNat w nI →
              st.mem (cp + 3) = BitVec.ofNat w nT →
              (∀ q : Fin nO, st.mem (cp + 4 + 2 * q.1) = BitVec.ofNat w (origV q) ∧
                st.mem (cp + 4 + 2 * q.1 + 1) = BitVec.ofNat w (origX q)) →
              (∀ j' : Fin nT,
                st.mem (cp + 4 + 2 * nO + nA + nI + 7 * j'.1 + 5) = BitVec.ofNat w (attF5 j') ∧
                st.mem (cp + 4 + 2 * nO + nA + nI + 7 * j'.1 + 6) = BitVec.ofNat w (attF6 j')) →
              (∀ b : Fin numOuter, st.mem (outerWPtr + b.1) = BitVec.ofNat w (outerW b)) →
              let sz_c : ℕ :=
                (∑ q : Fin nO, (1 + if origV q = 0 ∧ origX q * 2 ^ s_exp < R then 2 ^ s_exp else 0)) +
                nA + nI +
                (∑ j' : Fin nT, if attF5 j' = 0 then 1 else
                  let b := attF6 j'
                  let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0
                  (aw + w - 1) / w)
              ∃ steps regs' mem',
                steps ≤ 60 * sz_c + 60 * nT + 70 ∧
                regs' 7 = BitVec.ofNat w SBase ∧
                mem' (SBase + 15) = BitVec.ofNat w sz_c ∧
                (∀ a, a ≠ SBase + 15 → a ≠ SBase + 16 → a ≠ SBase + 17 → a ≠ SBase + 20 → mem' a = st.mem a) ∧
                detExec prog steps st { st with pc := pcSize + 168, regs := regs', mem := mem' }) ∧
      -- (3a) `phase4BinCheckProg`: fits in current slot
      (∀ {w : ℕ} (_hw : 1 ≤ w) {prog : RAMProgram} {pcBin pc5 SBase memBound curPkts sz_c N_pkt : ℕ},
        progAt prog pcBin (phase4BinCheckProg pcBin pc5) →
        memBound + 19 ≤ SBase → SBase + 32 < 2 ^ w →
        curPkts + sz_c ≤ N_pkt → N_pkt < 2 ^ w →
        ∀ (st : RAMState w), st.pc = pcBin → st.halted = false →
          st.regs 7 = BitVec.ofNat w SBase →
          st.mem SBase = BitVec.ofNat w memBound →
          st.mem (SBase + 10) = BitVec.ofNat w curPkts →
          st.mem (SBase + 15) = BitVec.ofNat w sz_c →
          st.mem (memBound + 9) = BitVec.ofNat w N_pkt →
          ∃ regs' : Fin 8 → BitVec w, regs' 7 = BitVec.ofNat w SBase ∧
            detExec prog 15 st { st with pc := pcBin + 72, regs := regs' }) ∧
      -- (3b) `phase4BinCheckProg`: advance to next slot
      (∀ {w : ℕ} (_hw : 1 ≤ w) {prog : RAMProgram}
        {pcBin pc5 SBase memBound curPkts sz_c N_pkt slot j chunkBase ℓ : ℕ},
        progAt prog pcBin (phase4BinCheckProg pcBin pc5) →
        memBound + 19 ≤ SBase → SBase + 32 < 2 ^ w →
        N_pkt < curPkts + sz_c → curPkts + sz_c < 2 ^ w →
        slot + 1 < j → j < 2 ^ w →
        ∀ (st : RAMState w), st.pc = pcBin → st.halted = false →
          st.regs 7 = BitVec.ofNat w SBase →
          st.mem SBase = BitVec.ofNat w memBound →
          st.mem (SBase + 9) = BitVec.ofNat w slot →
          st.mem (SBase + 10) = BitVec.ofNat w curPkts →
          st.mem (SBase + 11) = BitVec.ofNat w chunkBase →
          st.mem (SBase + 15) = BitVec.ofNat w sz_c →
          st.mem (memBound + 8) = BitVec.ofNat w ℓ →
          st.mem (memBound + 9) = BitVec.ofNat w N_pkt →
          st.mem (memBound + 10) = BitVec.ofNat w j →
          ∃ regs' : Fin 8 → BitVec w, regs' 7 = BitVec.ofNat w SBase ∧
            detExec prog 46 st
              { st with
                pc := pcBin + 72
                regs := regs'
                mem := fun a =>
                  if a = SBase + 9 then BitVec.ofNat w (slot + 1)
                  else if a = SBase + 10 then BitVec.ofNat w 0
                  else if a = SBase + 11 then BitVec.ofNat w (chunkBase + ℓ)
                  else if a = SBase + 12 then BitVec.ofNat w (chunkBase + ℓ)
                  else st.mem a }) ∧
      -- (3c) `phase4BinCheckProg`: full batch mid-flush to `pc5`
      (∀ {w : ℕ} (_hw : 1 ≤ w) {prog : RAMProgram}
        {pcBin pc5 SBase memBound curPkts sz_c N_pkt slot j : ℕ},
        progAt prog pcBin (phase4BinCheckProg pcBin pc5) →
        memBound + 19 ≤ SBase → SBase + 32 < 2 ^ w →
        N_pkt < curPkts + sz_c → curPkts + sz_c < 2 ^ w →
        slot + 1 = j → j < 2 ^ w →
        ∀ (st : RAMState w), st.pc = pcBin → st.halted = false →
          st.regs 7 = BitVec.ofNat w SBase →
          st.mem SBase = BitVec.ofNat w memBound →
          st.mem (SBase + 9) = BitVec.ofNat w slot →
          st.mem (SBase + 10) = BitVec.ofNat w curPkts →
          st.mem (SBase + 15) = BitVec.ofNat w sz_c →
          st.mem (memBound + 9) = BitVec.ofNat w N_pkt →
          st.mem (memBound + 10) = BitVec.ofNat w j →
          ∃ regs' : Fin 8 → BitVec w, regs' 7 = BitVec.ofNat w SBase ∧
            detExec prog 29 st
              { st with pc := pc5, regs := regs', mem := Function.update st.mem (SBase + 19) (BitVec.ofNat w 0) }) ∧
      -- (3d) `phase4BinCheckProg`: post-flush return at `pcBin + 56`
      (∀ {w : ℕ} {prog : RAMProgram} {pcBin pc5 SBase batchBufBase : ℕ},
        progAt prog pcBin (phase4BinCheckProg pcBin pc5) →
        SBase + 32 < 2 ^ w →
        ∀ (st : RAMState w), st.pc = pcBin + 56 → st.halted = false →
          st.regs 7 = BitVec.ofNat w SBase →
          st.mem (SBase + 6) = BitVec.ofNat w batchBufBase →
          ∃ regs' : Fin 8 → BitVec w, regs' 7 = BitVec.ofNat w SBase ∧
            detExec prog 16 st
              { st with
                pc := pcBin + 72
                regs := regs'
                mem := fun a =>
                  if a = SBase + 9 then BitVec.ofNat w 0
                  else if a = SBase + 10 then BitVec.ofNat w 0
                  else if a = SBase + 11 then BitVec.ofNat w batchBufBase
                  else if a = SBase + 12 then BitVec.ofNat w batchBufBase
                  else st.mem a }) := by
  sorry

end SimpleOmega94
