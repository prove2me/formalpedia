-- Prove2me | Theorems.hex_e2.hex_d0.Thm_AesGcmPlain_E256_c1_acc_pg
-- name    : AesGcmPlain.E256.c1_acc_pg
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:49:45.389296+00:00
-- url     : https://prove2.me/theorems/e2d055c4-4d3c-5db4-a844-0955afd074cb
-- title:
--   AesGcmPlain.E256.c1_acc_pg (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain.E256`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain`):
--
--   ```lean
--   theorem c1_acc_pg (hH : HRegs H s.vregs.regs) (h8 : s.vregs.regs 8#5 = swap64 w)
--       (h9 : s.vregs.regs 9#5 = L) (h10 : s.vregs.regs 10#5 = M) (h11 : s.vregs.regs 11#5 = Hh) :
--       let s' := runI iE256C1 s
--       let c := blkOf (s.vregs.regs 5#5) ^^^ w
--       s'.vregs.regs 9#5 = L ^^^ pm (lo c) (lo (tw H 2)) ∧
--       s'.vregs.regs 11#5 = Hh ^^^ pm (hi c) (hi (tw H 2)) ∧
--       s'.vregs.regs 10#5 = M ^^^ pm (lo c ^^^ hi c) (lo (tw H 2) ^^^ hi (tw H 2)) ∧
--       s'.vregs.regs 8#5 = 0
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.hi`, `AesGcmAllFw.lo`, `AesGcmAllFw.pm`, `AesGcmKdec.swap64`, `AesGcmPlain.HRegs`, `AesGcmPlain.blkOf`, `AesGcmPlain.iE256C1`, `AesGcmPlain.runI` and `AesGcmPlain.E256.tw` (definitions bundle `PlnG000` of this split).
--
--   **Used by.** The proof of `AesGcmPlain.E256.c1_step_pg` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof), Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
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
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable (H L M Hh w : BitVec 128) (s : State)

theorem c1_acc_pg (hH : HRegs H s.vregs.regs) (h8 : s.vregs.regs 8#5 = swap64 w)
    (h9 : s.vregs.regs 9#5 = L) (h10 : s.vregs.regs 10#5 = M) (h11 : s.vregs.regs 11#5 = Hh) :
    let s' := runI iE256C1 s
    let c := blkOf (s.vregs.regs 5#5) ^^^ w
    s'.vregs.regs 9#5 = L ^^^ pm (lo c) (lo (tw H 2)) ∧
    s'.vregs.regs 11#5 = Hh ^^^ pm (hi c) (hi (tw H 2)) ∧
    s'.vregs.regs 10#5 = M ^^^ pm (lo c ^^^ hi c) (lo (tw H 2) ^^^ hi (tw H 2)) ∧
    s'.vregs.regs 8#5 = 0 := by
  sorry

end

end AesGcmPlain.E256
end
