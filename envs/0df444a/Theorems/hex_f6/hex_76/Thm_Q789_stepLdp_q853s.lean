-- Prove2me | Theorems.hex_f6.hex_76.Thm_Q789_stepLdp_q853s
-- name    : Q789.stepLdp_q853s
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T17:53:48.971763+00:00
-- url     : https://prove2.me/theorems/f67657ca-168e-5d8d-8615-0bdfdf1a3e04
-- title:
--   Q789.stepLdp_q853s (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.glueSealOk_of_heapOk_errOk_v2` and `ChachaPolyCt.glueOpenOk_of_heapOk_errOk_v2`, carved for this platform from the Lean development *Machine-code proofs of the seal and open methods (M13, M14, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.glueSealOk_of_heapOk_errOk_v2 and ChachaPolyCt.glueOpenOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q789`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem stepLdp_q853s (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5)
--       (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
--       (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) addr))
--       (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
--       (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
--       (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
--       (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
--       (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
--       (hr1 : ∀ b, RwN (S b).mem ea 8) (hr2 : ∀ b, RwN (S b).mem (ea + 8#64) 8)
--       (hv1 : ∀ b, (S b).mem.read64 ea = v1 b) (hv2 : ∀ b, (S b).mem.read64 (ea + 8#64) = v2 b)
--       (h : Reach k s₀ (fun b => { S b with
--         regs := ((S b).regs.write d1 (v1 b)).write d2 (v2 b),
--         pc := pcv + 4#64 }) Q)
--       (hm : ¬ InMain pcv := by unfold InMain; decide) :
--       Reach k s₀ S Q
--   ```
--
--   **Definitions.** The statement is written with `Q789.Good`, `Q789.Reach`, `Q789.RwN` and `Q789.word` (definitions bundle `Q853S000` of this split).
--
--   **Used by.** The proofs of `Q791.GSealC.branchC_q853s` and `Q791.GSealC.gseal_cN_q853s` of this split import it.
-- source:
--   the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model), Machine-code proofs of the seal and open methods (M13, M14, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.glueSealOk_of_heapOk_errOk_v2 and ChachaPolyCt.glueOpenOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_f6.hex_ed.Def_Q853S000

section

open Arm64 ChachaPolyCt

namespace Q789

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem stepLdp_q853s (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr1 : ∀ b, RwN (S b).mem ea 8) (hr2 : ∀ b, RwN (S b).mem (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).mem.read64 ea = v1 b) (hv2 : ∀ b, (S b).mem.read64 (ea + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      regs := ((S b).regs.write d1 (v1 b)).write d2 (v2 b),
      pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  sorry

end Q789
end
