-- Prove2me | Theorems.hex_ea.hex_8e.Thm_ChachaPoly2Kopen_ML_loop_kop2
-- name    : ChachaPoly2Kopen.ML.loop_kop2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T17:15:07.262556+00:00
-- url     : https://prove2.me/theorems/ea8eb40c-85d7-5a19-af2a-0c852d80ec1c
-- title:
--   ChachaPoly2Kopen.ML.loop_kop2 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyBoringssl.internalOk_chacha20_poly1305_open_v2`, carved for this platform from the Lean development *Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2 (second edition, AeadSpecV2)* by the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 open kernel: entry, 128-byte path, key block, main loop, 192/128/64-byte tails, 16-byte store loop, last partial block, finalize). The statement and its proof are that development's. It formalizes the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_open_v2 of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64 (second edition). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `ChachaPoly2Kopen.ML`, with `open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 Poly1305Boringssl ChachaPoly2Kern`):
--
--   ```lean
--   theorem loop_kop2 (c : Ctx) (hc : Hyp c) {k H : Nat} (hk16 : k % 16 = 0) {Q : State → Prop}
--       (KX : ∀ s', XInv c k H s' → Reach c.cpu c.p s' Q) :
--       ∀ n : Nat, ∀ d h e6 e7 s, Bod e6 e7 ≤ n → AInv c k d h e6 e7 s → AAr c k H d h e6 e7 →
--         Reach c.cpu c.p s Q
--   ```
--
--   **Definitions.** The statement is written with `ChachaPoly2Fw.Reach`, `ChachaPoly2Kopen.Ctx`, `ChachaPoly2Kopen.Hyp`, `ChachaPoly2Kopen.Ctx.p`, `ChachaPoly2Kopen.ML.AAr`, `ChachaPoly2Kopen.ML.AInv`, `ChachaPoly2Kopen.ML.Bod` and `ChachaPoly2Kopen.ML.XInv` (definitions bundle `Kop2000` of this split).
--
--   **Used by.** The proof of `ChachaPolyBoringssl.internalOk_chacha20_poly1305_open_v2` of this split imports it.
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

namespace ChachaPoly2Kopen.ML

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 Poly1305Boringssl ChachaPoly2Kern

theorem loop_kop2 (c : Ctx) (hc : Hyp c) {k H : Nat} (hk16 : k % 16 = 0) {Q : State → Prop}
    (KX : ∀ s', XInv c k H s' → Reach c.cpu c.p s' Q) :
    ∀ n : Nat, ∀ d h e6 e7 s, Bod e6 e7 ≤ n → AInv c k d h e6 e7 s → AAr c k H d h e6 e7 →
      Reach c.cpu c.p s Q := by
  sorry

end ChachaPoly2Kopen.ML
end
