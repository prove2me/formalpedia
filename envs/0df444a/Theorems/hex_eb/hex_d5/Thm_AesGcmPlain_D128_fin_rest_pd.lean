-- Prove2me | Theorems.hex_eb.hex_d5.Thm_AesGcmPlain_D128_fin_rest_pd
-- name    : AesGcmPlain.D128.fin_rest_pd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:48:42.324092+00:00
-- url     : https://prove2.me/theorems/ebd5dd16-1529-5848-b9f1-4efe154f76f9
-- title:
--   AesGcmPlain.D128.fin_rest_pd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false))* by the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain.D128`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain`):
--
--   ```lean
--   theorem fin_rest_pd (s : State) (pc : BitVec 64)
--       (h1 : s.regs.regs 1#5 &&& 0x000000000000007f#64 = 0#64) :
--       let u := runI iD128F2 (shlS (runI iD128F1 s) pc)
--       u.mem = Memory.write128 (Memory.write64 (Memory.write64 (Memory.writeSized s.mem .W32
--         (s.regs.regs 16#5 + 0x000000000000000c#64) (revW (s.regs.regs 12#5))) (s.regs.regs 2#5)
--         (s.regs.regs 6#5)) (s.regs.regs 2#5 + 8#64) (s.regs.regs 7#5)) (s.regs.regs 3#5)
--         (u.vregs.regs 11#5) ∧
--       u.regs.regs 0#5 = s.regs.regs 15#5 ∧ u.sp = s.sp ∧
--       (∀ r, r ∉ [0#5, 1#5, 4#5, 5#5, 6#5, 7#5, 9#5, 10#5, 13#5, 14#5] → u.regs.regs r = s.regs.regs r)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmPlain.iD128F1`, `AesGcmPlain.iD128F2`, `AesGcmPlain.revW`, `AesGcmPlain.runI` and `AesGcmPlain.shlS` (definitions bundle `PlnD000` of this split).
--
--   **Used by.** The proof of `AesGcmPlain.D128.fin_step_pd` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676), Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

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
import Definitions.hex_cb.hex_7b.Def_PlnD000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D128

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

theorem fin_rest_pd (s : State) (pc : BitVec 64)
    (h1 : s.regs.regs 1#5 &&& 0x000000000000007f#64 = 0#64) :
    let u := runI iD128F2 (shlS (runI iD128F1 s) pc)
    u.mem = Memory.write128 (Memory.write64 (Memory.write64 (Memory.writeSized s.mem .W32
      (s.regs.regs 16#5 + 0x000000000000000c#64) (revW (s.regs.regs 12#5))) (s.regs.regs 2#5)
      (s.regs.regs 6#5)) (s.regs.regs 2#5 + 8#64) (s.regs.regs 7#5)) (s.regs.regs 3#5)
      (u.vregs.regs 11#5) ∧
    u.regs.regs 0#5 = s.regs.regs 15#5 ∧ u.sp = s.sp ∧
    (∀ r, r ∉ [0#5, 1#5, 4#5, 5#5, 6#5, 7#5, 9#5, 10#5, 13#5, 14#5] → u.regs.regs r = s.regs.regs r) := by
  sorry

end AesGcmPlain.D128
end
