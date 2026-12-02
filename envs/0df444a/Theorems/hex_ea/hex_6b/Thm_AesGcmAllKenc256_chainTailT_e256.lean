-- Prove2me | Theorems.hex_ea.hex_6b.Thm_AesGcmAllKenc256_chainTailT_e256
-- name    : AesGcmAllKenc256.chainTailT_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:55:05.617155+00:00
-- url     : https://prove2.me/theorems/ea6b8e9a-e2fb-520a-9d98-1ec3d500c385
-- title:
--   AesGcmAllKenc256.chainTailT_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc256`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll`):
--
--   ```lean
--   theorem chainTailT_e256 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
--       (hH : RdT s.mem (baseVal s (some 3#5)))
--       (hK : Rd s.mem (baseVal s (some 8#5)) 240)
--       (hM : Rd s.mem (baseVal s (some 10#5)) 8)
--       (h : ∀ d : BitVec 5 → Nat, Rel [3#5, 8#5, 10#5] s d (runI iTail s) → d 3#5 = 0 → d 8#5 = 0 → d 10#5 = 0 → Q (runI iTail s)) :
--       chain Q iTail s
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllKenc256.Rd`, `AesGcmAllKenc256.RdT`, `AesGcmAllKenc256.baseVal`, `AesGcmAllKenc256.iTail` and `AesGcmAllKenc256.runI` (definitions bundle `Kd256B000` of this split); `AesGcmAllKenc256.Rel` and `AesGcmAllKenc256.chain` (definitions bundle `Kd256B002` of this split).
--
--   **Used by.** The proof of `AesGcmAllKenc256.run_mid_e256` of this split imports it.
-- source:
--   the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true; after the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_50.hex_0f.Def_Kd256B002

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem chainTailT_e256 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (hK : Rd s.mem (baseVal s (some 8#5)) 240)
    (hM : Rd s.mem (baseVal s (some 10#5)) 8)
    (h : ∀ d : BitVec 5 → Nat, Rel [3#5, 8#5, 10#5] s d (runI iTail s) → d 3#5 = 0 → d 8#5 = 0 → d 10#5 = 0 → Q (runI iTail s)) :
    chain Q iTail s := by
  sorry

end AesGcmAllKenc256
end
