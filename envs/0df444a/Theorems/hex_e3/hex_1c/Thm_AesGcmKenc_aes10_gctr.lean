-- Prove2me | Theorems.hex_e3.hex_1c.Thm_AesGcmKenc_aes10_gctr
-- name    : AesGcmKenc.aes10_gctr
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:32:38.063555+00:00
-- url     : https://prove2.me/theorems/e31cf8de-eddc-5b08-ab58-9d22e847477d
-- title:
--   AesGcmKenc.aes10_gctr (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 16 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc`, with `open Arm64 AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem aes10_gctr (key : List (BitVec 8)) (hk : key.length = 16) (K : Nat → BitVec 128)
--       (hK : KeysOk key K) (p c0 : BitVec 128) (j : Nat) :
--       leBytes 16 (p ^^^ aes10 K (ctrBlk c0 j)) =
--         gctr key (incN j (blockOfBytes (leBytes 16 c0))) (leBytes 16 p)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc.KeysOk`, `AesGcmKenc.aes10` and `AesGcmKenc.ctrBlk` (definitions bundle `Ke128B000` of this split).
--
--   **Used by.** The proofs of `AesGcmKenc.front_run`, `AesGcmKenc.loop_run` and `AesGcmKenc.run_mid` of this split import it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 16 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_85.hex_fb.Def_Ke128B000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc

open Arm64 AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

theorem aes10_gctr (key : List (BitVec 8)) (hk : key.length = 16) (K : Nat → BitVec 128)
    (hK : KeysOk key K) (p c0 : BitVec 128) (j : Nat) :
    leBytes 16 (p ^^^ aes10 K (ctrBlk c0 j)) =
      gctr key (incN j (blockOfBytes (leBytes 16 c0))) (leBytes 16 p) := by
  sorry

end AesGcmKenc
end
