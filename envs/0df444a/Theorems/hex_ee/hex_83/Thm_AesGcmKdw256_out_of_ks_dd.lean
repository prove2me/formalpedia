-- Prove2me | Theorems.hex_ee.hex_83.Thm_AesGcmKdw256_out_of_ks_dd
-- name    : AesGcmKdw256.out_of_ks_dd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:37:02.231159+00:00
-- url     : https://prove2.me/theorems/ee83e062-33b6-5d3c-bd35-c46bca96d46d
-- title:
--   AesGcmKdw256.out_of_ks_dd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmullSha3 (kernelSpecF 80 {16,24,32} false))* by the submitter, written with Claude (machine walk ported from the decrypt-kernel batch q500 and the encrypt-kernel batches q487/q499). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKdw256`, with `open AesGcmKdw`, `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem out_of_ks_dd {g : LG} {m0 : Memory} (L : Layout g m0) {v p : BitVec 128} {b : Nat}
--       (hk : KS g m0 v b) (hb : b < g.N) (hp : leBytes 16 p = inB g b) :
--       leBytes 16 (p ^^^ v ^^^ K14 g m0) = outB g b
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKdw256.K14`, `AesGcmKdw256.KS`, `AesGcmKdw256.LG`, `AesGcmKdw256.Layout`, `AesGcmKdw256.inB` and `AesGcmKdw256.outB` (definitions bundle `KdwD000` of this split).
--
--   **Used by.** The proofs of `AesGcmKdw256.tail_run_nl_dd` and `AesGcmKdw256.tstart_step_dd` of this split import it.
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
set_option linter.unusedSimpArgs false

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

theorem out_of_ks_dd {g : LG} {m0 : Memory} (L : Layout g m0) {v p : BitVec 128} {b : Nat}
    (hk : KS g m0 v b) (hb : b < g.N) (hp : leBytes 16 p = inB g b) :
    leBytes 16 (p ^^^ v ^^^ K14 g m0) = outB g b := by
  sorry

end AesGcmKdw256
end
