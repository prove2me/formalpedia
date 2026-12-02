-- Prove2me | Theorems.hex_ff.hex_fd.Thm_AesGcmKdw192_seg_ghash_dd
-- name    : AesGcmKdw192.seg_ghash_dd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:24:17.321406+00:00
-- url     : https://prove2.me/theorems/fffd78b1-ef9f-5ffc-a381-4affc799274b
-- title:
--   AesGcmKdw192.seg_ghash_dd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false))* by the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw192`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdw`):
--
--   ```lean
--   theorem seg_ghash_dd (L : Layout g m0) {s : State} {off k : Nat} (I : At pl ex g m0 off k s)
--       (hk : k ≤ g.N) :
--       red8 (redc s) (accL (pows s)) (accH (pows s)) (accM (mids s)) = g.acc k
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw192.At`, `AesGcmKdw192.LG`, `AesGcmKdw192.Layout`, `AesGcmKdw192.accH`, `AesGcmKdw192.accL`, `AesGcmKdw192.accM`, `AesGcmKdw192.mids`, `AesGcmKdw192.pows`, `AesGcmKdw192.red8`, `AesGcmKdw192.redc` and `AesGcmKdw192.LG.acc` (definitions bundle `KdwD000` of this split).
--
--   **Used by.** The proofs of `AesGcmKdw192.after_loop_dd` and `AesGcmKdw192.loop_to_tail_dd` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499), Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_ac.hex_4e.Def_KdwD000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem seg_ghash_dd (L : Layout g m0) {s : State} {off k : Nat} (I : At pl ex g m0 off k s)
    (hk : k ≤ g.N) :
    red8 (redc s) (accL (pows s)) (accH (pows s)) (accM (mids s)) = g.acc k := by
  sorry

end

end AesGcmKdw192
end
