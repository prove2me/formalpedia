-- Prove2me | Theorems.hex_fe.hex_38.Thm_Q812AS_nestEnframe_q851l
-- name    : Q812AS.nestEnframe_q851l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T14:13:04.969949+00:00
-- url     : https://prove2.me/theorems/fe380cb5-7750-5f76-8914-3ee89400fac1
-- title:
--   Q812AS.nestEnframe_q851l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.ml2_allocSlotOk_v3`, carved for this platform from the Lean development *Machine-code proof of musl mallocng's alloc_slot contract (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the statement ChachaPolyCt.ml2_allocSlotOk_v3 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q812AS`, with `open Arm64 ChachaPolyCt Mng`, `open Q812C (TR upd)`, `open Q812L2`, `open Q812CI (tA tOff0 tSm tOff tRem tM1 tM2 tM3 tM4 enM tO )`):
--
--   ```lean
--   theorem nestEnframe_q851l {MT G C : BitVec 64} {Z idx n cnt : Nat} {B3 : BitVec 8} {H16 : BitVec 16}
--       (hS : ∀ b, SV (E b) (S b) 0x100c5b4#64 SP (m b) (v b) (ps b) (O b))
--       (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
--       (h1 : ∀ b, v b 1#5 = BitVec.ofNat 64 idx) (h2 : ∀ b, v b 2#5 = C)
--       (h3 : ∀ b, v b 3#5 = BitVec.ofNat 64 n) (h5 : ∀ b, v b 5#5 = BitVec.ofNat 64 n)
--       (h6 : ∀ b, v b 6#5 = BitVec.ofNat 64 Z) (h7 : ∀ b, v b 7#5 = MT)
--       (h20 : ∀ b, v b 20#5 = BitVec.ofNat 64 cnt)
--       (hG : ∀ b, U64At (m b) (MT + 0x10#64) G)
--       (hz : ∀ b, (m b).read8 (tA G Z idx 0) = 0#8)
--       (hb3 : ∀ b, (m b).read8 (tA G Z idx 1) = B3)
--       (hh : B3 ≠ 0#8 → ∀ b, (m b).read16 (tA G Z idx 2) = H16)
--       (hrw : ∀ b c, c < Z → IsRw (m b) (tA G Z idx c))
--       (hZ16 : Z % 16 = 0) (hreq : n + 4 ≤ Z) (hidx : idx < 32) (hZ : Z < 2 ^ 60)
--       (hrem : Z - 4 - n < 2 ^ 31) (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hcnt : cnt + 1 < 2 ^ 31)
--       (hMT : ∀ c, c < Z → ∀ y, y < 8 → MT + 0x10#64 + BitVec.ofNat 64 y ≠ tA G Z idx c)
--       (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
--         SV (E b) (T b) 0x100c6a0#64 SP (enM G Z idx n (tO B3 H16 C Z n) (m b)) w none (O b) ∧
--         w 0#5 = tA G Z idx (4 + 16 * tO B3 H16 C Z n) ∧ w 3#5 = BitVec.ofNat 64 (cnt + 1) ∧
--         ∀ j : BitVec 5, 12 ≤ j.toNat ∨ j.toNat = 7 → w j = v b j) → TR k s T Q) :
--       TR k s S Q
--   ```
--
--   **Definitions.** The statement is written with `Q812C.TR`, `Q812CI.enM`, `Q812CI.tA`, `Q812CI.tO` and `Q812L2.SV` (definitions bundle `Q851L000` of this split).
--
--   **Used by.** The proof of `Q812AS.nestPostX_of_q851l` of this split imports it.
-- source:
--   the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model), Machine-code proof of musl mallocng's alloc_slot contract (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved; after the statement ChachaPolyCt.ml2_allocSlotOk_v3 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_9a.hex_61.Def_ChachaPolyCt_StateInvTrim
import Definitions.hex_a2.hex_13.Def_Q851L000

section

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR upd)
open Q812L2
open Q812CI (tA tOff0 tSm tOff tRem tM1 tM2 tM3 tM4 enM tO )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

set_option maxHeartbeats 1600000 in
theorem nestEnframe_q851l {MT G C : BitVec 64} {Z idx n cnt : Nat} {B3 : BitVec 8} {H16 : BitVec 16}
    (hS : ∀ b, SV (E b) (S b) 0x100c5b4#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (h1 : ∀ b, v b 1#5 = BitVec.ofNat 64 idx) (h2 : ∀ b, v b 2#5 = C)
    (h3 : ∀ b, v b 3#5 = BitVec.ofNat 64 n) (h5 : ∀ b, v b 5#5 = BitVec.ofNat 64 n)
    (h6 : ∀ b, v b 6#5 = BitVec.ofNat 64 Z) (h7 : ∀ b, v b 7#5 = MT)
    (h20 : ∀ b, v b 20#5 = BitVec.ofNat 64 cnt)
    (hG : ∀ b, U64At (m b) (MT + 0x10#64) G)
    (hz : ∀ b, (m b).read8 (tA G Z idx 0) = 0#8)
    (hb3 : ∀ b, (m b).read8 (tA G Z idx 1) = B3)
    (hh : B3 ≠ 0#8 → ∀ b, (m b).read16 (tA G Z idx 2) = H16)
    (hrw : ∀ b c, c < Z → IsRw (m b) (tA G Z idx c))
    (hZ16 : Z % 16 = 0) (hreq : n + 4 ≤ Z) (hidx : idx < 32) (hZ : Z < 2 ^ 60)
    (hrem : Z - 4 - n < 2 ^ 31) (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hcnt : cnt + 1 < 2 ^ 31)
    (hMT : ∀ c, c < Z → ∀ y, y < 8 → MT + 0x10#64 + BitVec.ofNat 64 y ≠ tA G Z idx c)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100c6a0#64 SP (enM G Z idx n (tO B3 H16 C Z n) (m b)) w none (O b) ∧
      w 0#5 = tA G Z idx (4 + 16 * tO B3 H16 C Z n) ∧ w 3#5 = BitVec.ofNat 64 (cnt + 1) ∧
      ∀ j : BitVec 5, 12 ≤ j.toNat ∨ j.toNat = 7 → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  sorry

end

end Q812AS
end
