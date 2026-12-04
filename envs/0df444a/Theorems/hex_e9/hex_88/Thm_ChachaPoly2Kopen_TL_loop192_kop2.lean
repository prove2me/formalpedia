-- Prove2me | Theorems.hex_e9.hex_88.Thm_ChachaPoly2Kopen_TL_loop192_kop2
-- name    : ChachaPoly2Kopen.TL.loop192_kop2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T17:15:21.128095+00:00
-- url     : https://prove2.me/theorems/e9883760-85f1-5e20-b54c-6ae5d921191c
-- title:
--   ChachaPoly2Kopen.TL.loop192_kop2 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyBoringssl.internalOk_chacha20_poly1305_open_v2`, carved for this platform from the Lean development *Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2 (second edition, AeadSpecV2)* by the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 open kernel: entry, 128-byte path, key block, main loop, 192/128/64-byte tails, 16-byte store loop, last partial block, finalize). The statement and its proof are that development's. It formalizes the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_open_v2 of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64 (second edition). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `ChachaPoly2Kopen.TL`, with `open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 Poly1305Boringssl ChachaPoly2Kern KM O128 ML TM`):
--
--   ```lean
--   theorem loop192_kop2 (c : Ctx) (hc : Hyp c) {k m : Nat} (KX : ∀ s', H192 c k m s' → Reach c.cpu c.p s' c.Q) :
--       ∀ n d h e6 e7 s, 10 - d ≤ n → d < 10 → L192 c k m d h e6 e7 s → A192 c k m d h e6 e7 →
--         Reach c.cpu c.p s c.Q
--   ```
--
--   **Definitions.** The statement is written with `ChachaPoly2Fw.Reach`, `ChachaPoly2Kopen.Ctx`, `ChachaPoly2Kopen.Hyp`, `ChachaPoly2Kopen.Ctx.Q`, `ChachaPoly2Kopen.Ctx.p`, `ChachaPoly2Kopen.TL.A192`, `ChachaPoly2Kopen.TL.H192` and `ChachaPoly2Kopen.TL.L192` (definitions bundle `Kop2000` of this split).
--
--   **Used by.** The proof of `ChachaPoly2Kopen.tail_ok_kop2` of this split imports it.
-- source:
--   the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 open kernel: entry, 128-byte path, key block, main loop, 192/128/64-byte tails, 16-byte store loop, last partial block, finalize), Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2 (second edition, AeadSpecV2); after the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_open_v2 of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64 (second edition)

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_21.hex_8a.Def_Kop2000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace ChachaPoly2Kopen.TL

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 Poly1305Boringssl ChachaPoly2Kern KM O128 ML TM

theorem loop192_kop2 (c : Ctx) (hc : Hyp c) {k m : Nat} (KX : ∀ s', H192 c k m s' → Reach c.cpu c.p s' c.Q) :
    ∀ n d h e6 e7 s, 10 - d ≤ n → d < 10 → L192 c k m d h e6 e7 s → A192 c k m d h e6 e7 →
      Reach c.cpu c.p s c.Q := by
  sorry

end ChachaPoly2Kopen.TL
end
