-- Prove2me | Theorems.hex_f0.hex_5d.Thm_ChachaPoly2Kopen_ML_setup_kop2
-- name    : ChachaPoly2Kopen.ML.setup_kop2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T17:15:07.64659+00:00
-- url     : https://prove2.me/theorems/f05dc5db-fd38-5903-bef7-cf857411b1e0
-- title:
--   ChachaPoly2Kopen.ML.setup_kop2 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyBoringssl.internalOk_chacha20_poly1305_open_v2`, carved for this platform from the Lean development *Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2 (second edition, AeadSpecV2)* by the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 open kernel: entry, 128-byte path, key block, main loop, 192/128/64-byte tails, 16-byte store loop, last partial block, finalize). The statement and its proof are that development's. It formalizes the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_open_v2 of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64 (second edition). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `ChachaPoly2Kopen.ML`, with `open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 Poly1305Boringssl ChachaPoly2Kern KM`):
--
--   ```lean
--   theorem setup_kop2 (c : Ctx) (hc : Hyp c) {k : Nat} (s : State) (hi : MainInv c k false s) (u : State)
--       (X0 : SF c s u 16984 s.regs.regs s.vregs.regs) {Q : State → Prop}
--       (K : ∀ s', Core c k s' → s'.pc = c.env.pl.base + BitVec.ofNat 64 17052 →
--         s'.regs.regs 3#5 = c.g.io.inp + BitVec.ofNat 64 k → vlist s' = cols0 c k → hrow s' = rows0 c k →
--         Poly c (c.x.take k) s' → (∀ i : BitVec 5, i ≠ 5#5 → i ≠ 11#5 → s'.regs.regs i = s.regs.regs i) →
--         Reach c.cpu c.p s' Q) :
--       Reach c.cpu c.p u Q
--   ```
--
--   **Definitions.** The statement is written with `ChachaPoly2Fw.Reach`, `ChachaPoly2Kopen.Ctx`, `ChachaPoly2Kopen.Hyp`, `ChachaPoly2Kopen.MainInv`, `ChachaPoly2Kopen.Poly`, `ChachaPoly2Kopen.hrow`, `ChachaPoly2Kopen.vlist`, `ChachaPoly2Kopen.Ctx.p`, `ChachaPoly2Kopen.Ctx.x`, `ChachaPoly2Kopen.ML.Core`, `ChachaPoly2Kopen.ML.SF`, `ChachaPoly2Kopen.ML.cols0` and `ChachaPoly2Kopen.ML.rows0` (definitions bundle `Kop2000` of this split).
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

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 Poly1305Boringssl ChachaPoly2Kern KM

theorem setup_kop2 (c : Ctx) (hc : Hyp c) {k : Nat} (s : State) (hi : MainInv c k false s) (u : State)
    (X0 : SF c s u 16984 s.regs.regs s.vregs.regs) {Q : State → Prop}
    (K : ∀ s', Core c k s' → s'.pc = c.env.pl.base + BitVec.ofNat 64 17052 →
      s'.regs.regs 3#5 = c.g.io.inp + BitVec.ofNat 64 k → vlist s' = cols0 c k → hrow s' = rows0 c k →
      Poly c (c.x.take k) s' → (∀ i : BitVec 5, i ≠ 5#5 → i ≠ 11#5 → s'.regs.regs i = s.regs.regs i) →
      Reach c.cpu c.p s' Q) :
    Reach c.cpu c.p u Q := by
  sorry

end ChachaPoly2Kopen.ML
end
