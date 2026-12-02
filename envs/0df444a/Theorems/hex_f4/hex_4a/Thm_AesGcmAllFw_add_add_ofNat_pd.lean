-- Prove2me | Theorems.hex_f4.hex_4a.Thm_AesGcmAllFw_add_add_ofNat_pd
-- name    : AesGcmAllFw.add_add_ofNat_pd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:45:46.431143+00:00
-- url     : https://prove2.me/theorems/f44ac352-5888-563e-8798-ca13837b43b9
-- title:
--   AesGcmAllFw.add_add_ofNat_pd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false))* by the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllFw`, with `open Arm64 Arm64.Obj`, `open AesGcmDebian (leBytes)`):
--
--   ```lean
--   theorem add_add_ofNat_pd (a : BitVec 64) (x y : Nat) :
--       a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y)
--   ```
--
--   **Used by.** The proofs of `AesGcmAllFw.canRead_slice_pd`, `AesGcmDebianAll.publicOk_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_dec_192_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_dec_256_kernel`, `AesGcmPlain.D128.c1_step_pd`, `AesGcmPlain.D128.c2_step_pd`, `AesGcmPlain.D128.c3_step_pd`, `AesGcmPlain.D128.d128_core_pd`, `AesGcmPlain.D128.fb_step_pd`, `AesGcmPlain.D128.fin_step_pd`, `AesGcmPlain.D128.lb_step_pd`, `AesGcmPlain.D128.mid_run_pd`, `AesGcmPlain.D128.tail_start_pd`, `AesGcmPlain.D128.tail_x5_pd`, `AesGcmPlain.D128.tc_start_pd`, `AesGcmPlain.D192.c1_step_pd`, `AesGcmPlain.D192.c2_step_pd`, `AesGcmPlain.D192.d192_core_pd`, `AesGcmPlain.D192.fb_step_pd`, `AesGcmPlain.D192.fin_step_pd`, `AesGcmPlain.D192.mid_run_pd`, `AesGcmPlain.D192.tail_run_pd`, `AesGcmPlain.D192.tail_start_pd`, `AesGcmPlain.D192.tail_x5_pd`, `AesGcmPlain.D192.tc_start_pd`, `AesGcmPlain.D256.c1_step_pd`, `AesGcmPlain.D256.c2_step_pd`, `AesGcmPlain.D256.d256_core_pd`, `AesGcmPlain.D256.fb_step_pd`, `AesGcmPlain.D256.fin_step_pd`, `AesGcmPlain.D256.loop_run_pd`, `AesGcmPlain.D256.mid_run_pd`, `AesGcmPlain.D256.tail_run_pd`, `AesGcmPlain.D256.tail_start_pd`, `AesGcmPlain.D256.tail_x5_pd`, `AesGcmPlain.D256.tc_start_pd`, `AesGcmPlain.end_mem_pd` and `AesGcmPlain.memAt_wb_pd` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676), Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

theorem add_add_ofNat_pd (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  sorry

end AesGcmAllFw
end
