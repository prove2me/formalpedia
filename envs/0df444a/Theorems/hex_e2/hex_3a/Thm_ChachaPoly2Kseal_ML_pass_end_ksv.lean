-- Prove2me | Theorems.hex_e2.hex_3a.Thm_ChachaPoly2Kseal_ML_pass_end_ksv
-- name    : ChachaPoly2Kseal.ML.pass_end_ksv
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T16:50:12.351643+00:00
-- url     : https://prove2.me/theorems/e23a8b2e-c525-5f6e-937a-006b67d5ef35
-- title:
--   ChachaPoly2Kseal.ML.pass_end_ksv (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyBoringssl.internalOk_chacha20_poly1305_seal_v2`, carved for this platform from the Lean development *Machine-code proof of chacha20_poly1305_seal (BoringSSL AArch64 assembly seal kernel, 1120 instructions) against kernelSealSpec 80 on semantics v2, second edition (AeadSpecV2)* by the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 kernel: entry, 128-byte path, 5-block set-up, main loop, 64/16-byte tails, last partial block with extra ciphertext, extra-ciphertext hash, finalize). The statement and its proof are that development's. It formalizes the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_seal_v2 of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64 (second edition). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `ChachaPoly2Kseal.ML`, with `open Arm64 Arm64.Obj ChachaPoly2KsFw ChachaPolyBoringssl ChachaPolyBoringsslV2 Poly1305Boringssl ChachaPoly2KsKern`):
--
--   ```lean
--   theorem pass_end_ksv (c : Ctx) (hc : Hyp c) (ht : KTail c) {k : Nat} (hk64 : k % 64 = 0) (hkl : k < c.n) (hk256 : 256 ≤ k)
--       (ih : k + 320 < c.n → ∀ s', MainInv c (k + 320) false s' → Reach c.cpu c.p s' c.Q)
--       (s : State) (hx : XInv c k s) : Reach c.cpu c.p s c.Q
--   ```
--
--   **Definitions.** The statement is written with `ChachaPoly2KsFw.Reach`, `ChachaPoly2Kseal.Ctx`, `ChachaPoly2Kseal.Hyp`, `ChachaPoly2Kseal.KTail`, `ChachaPoly2Kseal.MainInv`, `ChachaPoly2Kseal.Ctx.Q`, `ChachaPoly2Kseal.Ctx.n`, `ChachaPoly2Kseal.Ctx.p` and `ChachaPoly2Kseal.ML.XInv` (definitions bundle `Ksv000` of this split).
--
--   **Used by.** The proof of `ChachaPolyBoringssl.internalOk_chacha20_poly1305_seal_v2` of this split imports it.
-- source:
--   the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 kernel: entry, 128-byte path, 5-block set-up, main loop, 64/16-byte tails, last partial block with extra ciphertext, extra-ciphertext hash, finalize), Machine-code proof of chacha20_poly1305_seal (BoringSSL AArch64 assembly seal kernel, 1120 instructions) against kernelSealSpec 80 on semantics v2, second edition (AeadSpecV2); after the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_seal_v2 of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64 (second edition)

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_6e.hex_2e.Def_Ksv000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace ChachaPoly2Kseal.ML

open Arm64 Arm64.Obj ChachaPoly2KsFw ChachaPolyBoringssl ChachaPolyBoringsslV2 Poly1305Boringssl ChachaPoly2KsKern

theorem pass_end_ksv (c : Ctx) (hc : Hyp c) (ht : KTail c) {k : Nat} (hk64 : k % 64 = 0) (hkl : k < c.n) (hk256 : 256 ≤ k)
    (ih : k + 320 < c.n → ∀ s', MainInv c (k + 320) false s' → Reach c.cpu c.p s' c.Q)
    (s : State) (hx : XInv c k s) : Reach c.cpu c.p s c.Q := by
  sorry

end ChachaPoly2Kseal.ML
end
