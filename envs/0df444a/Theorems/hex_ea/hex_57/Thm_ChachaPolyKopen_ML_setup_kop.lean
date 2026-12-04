-- Prove2me | Theorems.hex_ea.hex_57.Thm_ChachaPolyKopen_ML_setup_kop
-- name    : ChachaPolyKopen.ML.setup_kop
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T12:44:47.430267+00:00
-- url     : https://prove2.me/theorems/ea575694-2a6a-5fc5-891c-8148888fb9df
-- title:
--   ChachaPolyKopen.ML.setup_kop: intermediate lemma of Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyBoringssl.internalOk_chacha20_poly1305_open`, carved for this platform from the Lean development *Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2* by the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 open kernel: entry, 128-byte path, key block, main loop, 192/128/64-byte tails, 16-byte store loop, last partial block, finalize). The statement and its proof are that development's. It formalizes the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_open of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `ChachaPolyKopen.ML`, with `open Arm64 Arm64.Obj ChachaPolyFw ChachaPolyBoringssl Poly1305Boringssl ChachaPolyKern KM`):
--
--   ```lean
--   theorem setup_kop (c : Ctx) (hc : Hyp c) {k : Nat} (s : State) (hi : MainInv c k false s) (u : State)
--       (X0 : SF c s u 16984 s.regs.regs s.vregs.regs) {Q : State → Prop}
--       (K : ∀ s', Core c k s' → s'.pc = c.env.pl.base + BitVec.ofNat 64 17052 →
--         s'.regs.regs 3#5 = c.g.io.inp + BitVec.ofNat 64 k → vlist s' = cols0 c k → hrow s' = rows0 c k →
--         Poly c (c.x.take k) s' → (∀ i : BitVec 5, i ≠ 5#5 → i ≠ 11#5 → s'.regs.regs i = s.regs.regs i) →
--         Reach c.cpu c.p s' Q) :
--       Reach c.cpu c.p u Q
--   ```
--
--   **Definitions.** The statement is written with `ChachaPolyFw.Reach`, `ChachaPolyKopen.Ctx`, `ChachaPolyKopen.Hyp`, `ChachaPolyKopen.MainInv`, `ChachaPolyKopen.Poly`, `ChachaPolyKopen.hrow`, `ChachaPolyKopen.vlist`, `ChachaPolyKopen.Ctx.p`, `ChachaPolyKopen.Ctx.x`, `ChachaPolyKopen.ML.Core`, `ChachaPolyKopen.ML.SF`, `ChachaPolyKopen.ML.cols0` and `ChachaPolyKopen.ML.rows0` (definitions bundle `Kop000` of this split).
--
--   **Used by.** The proof of `ChachaPolyBoringssl.internalOk_chacha20_poly1305_open` of this split imports it.
-- source:
--   the submitter, written with Claude (label invariants of the NEON ChaCha20 and interleaved Poly1305 open kernel: entry, 128-byte path, key block, main loop, 192/128/64-byte tails, 16-byte store loop, last partial block, finalize), Machine-code proof of chacha20_poly1305_open (BoringSSL AArch64 assembly open kernel, 1284 instructions) against kernelOpenSpec 80 on semantics v2; after the milestone ChachaPolyBoringssl.internalOk_chacha20_poly1305_open of the prove2.me mission BoringSSL ChaCha20-Poly1305 and XChaCha20-Poly1305 EVP_AEAD API on AArch64

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_f1.hex_5d.Def_ChachaPolyBoringssl_AeadSpec
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_9c.hex_b9.Def_Kop000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace ChachaPolyKopen.ML

open Arm64 Arm64.Obj ChachaPolyFw ChachaPolyBoringssl Poly1305Boringssl ChachaPolyKern KM

theorem setup_kop (c : Ctx) (hc : Hyp c) {k : Nat} (s : State) (hi : MainInv c k false s) (u : State)
    (X0 : SF c s u 16984 s.regs.regs s.vregs.regs) {Q : State → Prop}
    (K : ∀ s', Core c k s' → s'.pc = c.env.pl.base + BitVec.ofNat 64 17052 →
      s'.regs.regs 3#5 = c.g.io.inp + BitVec.ofNat 64 k → vlist s' = cols0 c k → hrow s' = rows0 c k →
      Poly c (c.x.take k) s' → (∀ i : BitVec 5, i ≠ 5#5 → i ≠ 11#5 → s'.regs.regs i = s.regs.regs i) →
      Reach c.cpu c.p s' Q) :
    Reach c.cpu c.p u Q := by
  sorry

end ChachaPolyKopen.ML
end
