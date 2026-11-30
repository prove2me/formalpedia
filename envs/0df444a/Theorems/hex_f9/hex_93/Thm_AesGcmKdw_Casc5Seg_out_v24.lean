-- Prove2me | Theorems.hex_f9.hex_93.Thm_AesGcmKdw_Casc5Seg_out_v24
-- name    : AesGcmKdw.Casc5Seg.out_v24
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T18:18:20.866126+00:00
-- url     : https://prove2.me/theorems/f9932bf8-9100-5341-9c6d-687648571f0f
-- title:
--   AesGcmKdw.Casc5Seg.out_v24 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2`, `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2` and `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against their AES-GCM bulk contracts kernelSpecNoWrap {16,24,32} false* by the submitter, written with Claude (machine walk ported from the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw.Casc5Seg`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmKdw AesGcmKdw.T`):
--
--   ```lean
--   theorem out_v24 (s : State) : (runI iCasc5 s).vregs.regs 24#5 =
--       (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64))
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw.iCasc5` and `AesGcmKdw.runI` (definitions bundle `KdwB000` of this split).
--
--   **Used by.** The proof of `AesGcmKdw.casc5_step` of this split imports it.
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

namespace AesGcmKdw.Casc5Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKdw AesGcmKdw.T

theorem out_v24 (s : State) : (runI iCasc5 s).vregs.regs 24#5 =
    (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64)) := by
  sorry

end AesGcmKdw.Casc5Seg
end
