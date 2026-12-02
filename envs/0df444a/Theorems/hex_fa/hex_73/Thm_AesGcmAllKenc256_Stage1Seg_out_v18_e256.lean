-- Prove2me | Theorems.hex_fa.hex_73.Thm_AesGcmAllKenc256_Stage1Seg_out_v18_e256
-- name    : AesGcmAllKenc256.Stage1Seg.out_v18_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:47:32.429813+00:00
-- url     : https://prove2.me/theorems/fa734ebe-3303-54f7-9ffc-a8cd98bcc110
-- title:
--   AesGcmAllKenc256.Stage1Seg.out_v18_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc256.Stage1Seg`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc256 AesGcmAllKenc256.T`):
--
--   ```lean
--   theorem out_v18_e256 (s : State) : (runI iStage1 s).vregs.regs 18#5 =
--       (pmull (xor8 (setLane (s.vregs.regs 27#5) 0 (getSimdLane ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5))) (setLane (s.vregs.regs 18#5) 0 (getSimdLane (s.vregs.regs 24#5) 64 1)))
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.rev64`, `AesGcmAllKenc256.pmull` and `AesGcmAllKenc256.runI` (definitions bundle `Kd256B000` of this split); `AesGcmAllKenc256.iStage1`, `AesGcmAllKenc256.setLane` and `AesGcmAllKenc256.xor8` (definitions bundle `Kd256B001` of this split).
--
--   **Used by.** The proof of `AesGcmAllKenc256.run_s1_e256` of this split imports it.
-- source:
--   the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true; after the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_06.hex_8b.Def_Kd256B000
import Definitions.hex_9d.hex_45.Def_Kd256B001

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256.Stage1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc256 AesGcmAllKenc256.T

theorem out_v18_e256 (s : State) : (runI iStage1 s).vregs.regs 18#5 =
    (pmull (xor8 (setLane (s.vregs.regs 27#5) 0 (getSimdLane ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5))) (setLane (s.vregs.regs 18#5) 0 (getSimdLane (s.vregs.regs 24#5) 64 1))) := by
  sorry

end AesGcmAllKenc256.Stage1Seg
end
