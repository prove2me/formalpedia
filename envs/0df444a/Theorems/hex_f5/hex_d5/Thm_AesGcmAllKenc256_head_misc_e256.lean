-- Prove2me | Theorems.hex_f5.hex_d5.Thm_AesGcmAllKenc256_head_misc_e256
-- name    : AesGcmAllKenc256.head_misc_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:55:42.200545+00:00
-- url     : https://prove2.me/theorems/f5d5376a-3151-5ddc-ae3b-df35fc59055f
-- title:
--   AesGcmAllKenc256.head_misc_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc256`, with `open Arm64 AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197`, `open HeadSeg in`):
--
--   ```lean
--   theorem head_misc_e256 (s : State) :
--       let s' := runI iHead s
--       s'.vregs.regs 19#5 = AesGcmAllFw.rev64 (ext8 (s.mem.read128 (s.regs.regs 3#5))
--         (s.mem.read128 (s.regs.regs 3#5))) ∧
--       s'.vregs.regs 28#5 = rk s 14 ∧ s'.vregs.regs 30#5 = hcN s 8 ∧ s'.vregs.regs 31#5 = fr_hone ∧
--       s'.mem = s.mem
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.rev64`, `AesGcmAllKenc256.ext8` and `AesGcmAllKenc256.runI` (definitions bundle `Kd256B000` of this split); `AesGcmAllKenc256.fr_hone`, `AesGcmAllKenc256.iHead` and `AesGcmAllKenc256.rk` (definitions bundle `Kd256B001` of this split); `AesGcmAllKenc256.hcN` (definitions bundle `Kd256B002` of this split).
--
--   **Used by.** The proof of `AesGcmAllKenc256.front_run_e256` of this split imports it.
-- source:
--   the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true; after the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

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
import Definitions.hex_50.hex_0f.Def_Kd256B002

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64 AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

open HeadSeg in
theorem head_misc_e256 (s : State) :
    let s' := runI iHead s
    s'.vregs.regs 19#5 = AesGcmAllFw.rev64 (ext8 (s.mem.read128 (s.regs.regs 3#5))
      (s.mem.read128 (s.regs.regs 3#5))) ∧
    s'.vregs.regs 28#5 = rk s 14 ∧ s'.vregs.regs 30#5 = hcN s 8 ∧ s'.vregs.regs 31#5 = fr_hone ∧
    s'.mem = s.mem := by
  sorry

end AesGcmAllKenc256
end
