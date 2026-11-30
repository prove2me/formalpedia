-- Prove2me | Theorems.hex_ee.hex_d8.Thm_AesGcmKenc256_head_regs_e256
-- name    : AesGcmKenc256.head_regs_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:35:56.343375+00:00
-- url     : https://prove2.me/theorems/eed8e90e-8c00-5a4b-8f1d-b88efd4398f5
-- title:
--   AesGcmKenc256.head_regs_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc256`, with `open Arm64 AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197`):
--
--   ```lean
--   theorem head_regs_e256 (s : State) :
--       let s' := runI iHead s
--       s'.regs.regs 4#5 = s.regs.regs 0#5 + (s.regs.regs 1#5 >>> 3) ∧
--       s'.regs.regs 5#5 = ((s.regs.regs 9#5 - ((0x001#12).zeroExtend 64)) &&& 0xffffffffffffff80#64) +
--         s.regs.regs 0#5 ∧
--       s'.regs.regs 10#5 = s.sp + ((0x040#12).zeroExtend 64) ∧
--       s'.pstate = (AddWithCarry64 (s.regs.regs 0#5) (~~~(((s.regs.regs 9#5 - ((0x001#12).zeroExtend 64))
--         &&& 0xffffffffffffff80#64) + s.regs.regs 0#5)) true).2
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc256.runI` (definitions bundle `Ke256B000` of this split); `AesGcmKenc256.iHead` (definitions bundle `Ke256B001` of this split).
--
--   **Used by.** The proofs of `AesGcmKenc256.renv_of_e256` and `AesGcmKenc256.run_mid_e256` of this split import it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_b6.hex_88.Def_Ke256B000
import Definitions.hex_55.hex_2d.Def_Ke256B001

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc256

open Arm64 AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

theorem head_regs_e256 (s : State) :
    let s' := runI iHead s
    s'.regs.regs 4#5 = s.regs.regs 0#5 + (s.regs.regs 1#5 >>> 3) ∧
    s'.regs.regs 5#5 = ((s.regs.regs 9#5 - ((0x001#12).zeroExtend 64)) &&& 0xffffffffffffff80#64) +
      s.regs.regs 0#5 ∧
    s'.regs.regs 10#5 = s.sp + ((0x040#12).zeroExtend 64) ∧
    s'.pstate = (AddWithCarry64 (s.regs.regs 0#5) (~~~(((s.regs.regs 9#5 - ((0x001#12).zeroExtend 64))
      &&& 0xffffffffffffff80#64) + s.regs.regs 0#5)) true).2 := by
  sorry

end AesGcmKenc256
end
