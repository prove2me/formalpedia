-- Prove2me | Theorems.hex_fa.hex_c1.Thm_AesGcmKdw_TStartSeg_out_flags
-- name    : AesGcmKdw.TStartSeg.out_flags
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:19:48.903125+00:00
-- url     : https://prove2.me/theorems/fac17063-4d49-5182-8d60-8a7befbb81d7
-- title:
--   AesGcmKdw.TStartSeg.out_flags (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw.TStartSeg`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmKdw AesGcmKdw.T`):
--
--   ```lean
--   theorem out_flags (s : State) : (runI iTStart s).pstate =
--       (AddWithCarry64 ((s.regs.regs 4#5) - (s.regs.regs 0#5)) (~~~((0x070#12).zeroExtend 64)) true).2
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw.iTStart` and `AesGcmKdw.runI` (definitions bundle `KdwB000` of this split).
--
--   **Used by.** The proof of `AesGcmKdw.tstart_step` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false; after the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_9c.hex_3c.Def_KdwB000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.TStartSeg
open Arm64 Arm64.Obj AesGcmFw AesGcmKdw AesGcmKdw.T

theorem out_flags (s : State) : (runI iTStart s).pstate =
    (AddWithCarry64 ((s.regs.regs 4#5) - (s.regs.regs 0#5)) (~~~((0x070#12).zeroExtend 64)) true).2 := by
  sorry

end AesGcmKdw.TStartSeg
end
