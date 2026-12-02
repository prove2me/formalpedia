-- Prove2me | Theorems.hex_e5.hex_ba.Thm_AesGcmPlain_memAt_wb_pg
-- name    : AesGcmPlain.memAt_wb_pg
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:53:42.694182+00:00
-- url     : https://prove2.me/theorems/e5ba8101-cf67-56d6-a994-a7072b9e4422
-- title:
--   AesGcmPlain.memAt_wb_pg (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 AesGcmAllFw AesGcmGh Sp80038D`):
--
--   ```lean
--   theorem memAt_wb_pg (L : Layout g m0) {m m' : Memory} {k n : Nat} (M : MemAt g m0 m k)
--       (hkn : k + n ≤ g.N) (f : Nat → BitVec 128)
--       (hw : m' = writeBlocks m (g.out + BitVec.ofNat 64 (16 * k)) f n)
--       (hf : ∀ i, i < n → leBytes 16 (f i) = (g.y.drop (16 * (k + i))).take 16) :
--       MemAt g m0 m' (k + n)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmPlain.LG`, `AesGcmPlain.Layout`, `AesGcmPlain.MemAt`, `AesGcmPlain.writeBlocks` and `AesGcmPlain.LG.y` (definitions bundle `PlnG000` of this split).
--
--   **Used by.** The proofs of `AesGcmPlain.E192.c1_step_pg`, `AesGcmPlain.E192.c2_step_pg`, `AesGcmPlain.E192.c3_step_pg`, `AesGcmPlain.E192.fb_step_pg`, `AesGcmPlain.E192.loop_run_pg`, `AesGcmPlain.E256.c1_step_pg`, `AesGcmPlain.E256.c2_step_pg`, `AesGcmPlain.E256.c3_step_pg`, `AesGcmPlain.E256.fb_step_pg`, `AesGcmPlain.E256.loop_step_pg` and `AesGcmPlain.end_mem_pg` of this split import it.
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
open Arm64 AesGcmAllFw AesGcmGh Sp80038D

section
variable {g : LG} {m0 : Memory}

theorem memAt_wb_pg (L : Layout g m0) {m m' : Memory} {k n : Nat} (M : MemAt g m0 m k)
    (hkn : k + n ≤ g.N) (f : Nat → BitVec 128)
    (hw : m' = writeBlocks m (g.out + BitVec.ofNat 64 (16 * k)) f n)
    (hf : ∀ i, i < n → leBytes 16 (f i) = (g.y.drop (16 * (k + i))).take 16) :
    MemAt g m0 m' (k + n) := by
  sorry

end

end AesGcmPlain
end
