-- Prove2me | Theorems.hex_fc.hex_9a.Thm_AesGcmPlain_aes_gctr_pg
-- name    : AesGcmPlain.aes_gctr_pg
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:53:42.707262+00:00
-- url     : https://prove2.me/theorems/fc9a9803-9b74-5090-98c2-4c4f54383748
-- title:
--   AesGcmPlain.aes_gctr_pg (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 AesGcmAllFw AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem aes_gctr_pg (key : List (BitVec 8)) (hnr : 1 ≤ rounds key.length) (K : Nat → BitVec 128)
--       (hK : KeysOkN (rounds key.length) key K) (p c0 : BitVec 128) (j : Nat) :
--       leBytes 16 (p ^^^ K (rounds key.length) ^^^ aesPre (rounds key.length) K (ctrW c0 j)) =
--         gctr key (incN j (blockOfBytes (leBytes 16 c0))) (leBytes 16 p)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmPlain.KeysOkN`, `AesGcmPlain.aesPre` and `AesGcmPlain.ctrW` (definitions bundle `PlnG000` of this split).
--
--   **Used by.** The proofs of `AesGcmPlain.E192.out_block_pg` and `AesGcmPlain.E256.out_block_pg` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof), Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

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
import Definitions.hex_16.hex_24.Def_PlnG000

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D Fips197

theorem aes_gctr_pg (key : List (BitVec 8)) (hnr : 1 ≤ rounds key.length) (K : Nat → BitVec 128)
    (hK : KeysOkN (rounds key.length) key K) (p c0 : BitVec 128) (j : Nat) :
    leBytes 16 (p ^^^ K (rounds key.length) ^^^ aesPre (rounds key.length) K (ctrW c0 j)) =
      gctr key (incN j (blockOfBytes (leBytes 16 c0))) (leBytes 16 p) := by
  sorry

end AesGcmPlain
end
