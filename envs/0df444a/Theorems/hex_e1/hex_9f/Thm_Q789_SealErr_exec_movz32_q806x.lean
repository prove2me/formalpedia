-- Prove2me | Theorems.hex_e1.hex_9f.Thm_Q789_SealErr_exec_movz32_q806x
-- name    : Q789.SealErr.exec_movz32_q806x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T17:34:31.119282+00:00
-- url     : https://prove2.me/theorems/e19fb433-7f01-5df1-8f7d-4037bd7866a4
-- title:
--   Q789.SealErr.exec_movz32_q806x (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk`, carved for this platform from the Lean development *Machine-code proof of the EVP_AEAD_CTX API (M16) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q789.SealErr`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem exec_movz32_q806x (s : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
--       execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) s
--         = { s with regs := s.regs.write d (imm.zeroExtend 64), pc := s.pc + 4#64 }
--   ```
--
--   **Used by.** The proofs of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk`, `Q791.Ctx.ctx_getIv_q806x`, `Q791.Ctx.ctx_tagLen_q806x`, `Q798.Init.ctx_initDir_q806x`, `Q798.Init.ctx_init_q806x`, `Q798.Init.ctx_new_q806x`, `Q798.Init.init_pathA_q806x`, `Q798.Init.new_pro_q806x`, `Q798.OpenvX.ctx_openv_q806x`, `Q798.OpenvX.from_setup_q806x`, `Q798.OpenvdW.ctx_openGather_q806x`, `Q798.SealW.callS_q806x`, `Q798.SealW.ctx_sealScatter_q806x` and `Q798.SealW.ctx_seal__q806x` of this split import it.
-- source:
--   the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model), Machine-code proof of the EVP_AEAD_CTX API (M16) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem exec_movz32_q806x (s : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) s
      = { s with regs := s.regs.write d (imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  sorry

end Q789.SealErr
end
