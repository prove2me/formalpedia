-- Prove2me | Theorems.hex_e7.hex_08.Thm_Q789_stepStr_q806x
-- name    : Q789.stepStr_q806x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T17:35:08.236949+00:00
-- url     : https://prove2.me/theorems/e708c029-184d-5d2b-bf16-9f69d063d34e
-- title:
--   Q789.stepStr_q806x: intermediate lemma of Machine-code proof of the EVP_AEAD_CTX API (M16) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk`, carved for this platform from the Lean development *Machine-code proof of the EVP_AEAD_CTX API (M16) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q789`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem stepStr_q806x (pcv : BitVec 64) (o : Nat) (sz : MemWidth) (rt : Reg)
--       (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
--       (hdec : decode (word o) = some (.str sz rt addr))
--       (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
--       (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
--       (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
--       (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
--       (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
--       (hw : ∀ b, RwN (S b).mem ea sz.bytes)
--       (hv : ∀ b, (S b).readReg64 rt = v b)
--       (h : Reach k s₀ (fun b => { S b with
--         mem := (S b).mem.writeSized sz ea (v b),
--         pc := pcv + 4#64 }) Q)
--       (hm : ¬ InMain pcv := by unfold InMain; decide) :
--       Reach k s₀ S Q
--   ```
--
--   **Definitions.** The statement is written with `Q789.Good`, `Q789.Reach`, `Q789.RwN` and `Q789.word` (definitions bundle `Q806X000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk`, `Q791.Ctx.ctx_cleanup_q806x`, `Q791.Ctx.ctx_tagLen_q806x`, `Q798.Init.ctx_free_q806x`, `Q798.Init.ctx_initDir_q806x`, `Q798.Init.ctx_init_q806x`, `Q798.Init.ctx_new_q806x`, `Q798.Init.init_pathA_q806x`, `Q798.Init.init_prefix_q806x`, `Q798.Init.new_pro_q806x`, `Q798.OpenvX.ctx_openv_q806x`, `Q798.OpenvX.from_setup_q806x`, `Q798.OpenvdW.ctx_openGather_q806x`, `Q798.SealW.callS_q806x`, `Q798.SealW.ctx_sealScatter_q806x` and `Q798.SealW.ctx_seal__q806x` of this split import it.
-- source:
--   the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model), Machine-code proof of the EVP_AEAD_CTX API (M16) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_5c.hex_3b.Def_Q806X000

section

open Arm64 ChachaPolyCt

namespace Q789

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem stepStr_q806x (pcv : BitVec 64) (o : Nat) (sz : MemWidth) (rt : Reg)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, RwN (S b).mem ea sz.bytes)
    (hv : ∀ b, (S b).readReg64 rt = v b)
    (h : Reach k s₀ (fun b => { S b with
      mem := (S b).mem.writeSized sz ea (v b),
      pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  sorry

end Q789
end
