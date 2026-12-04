-- Prove2me | Theorems.hex_fb.hex_23.Thm_ChachaPolyBoringssl_internalOkAll_CRYPTO_chacha_20_v2_nonce_lent
-- name    : ChachaPolyBoringssl.internalOkAll_CRYPTO_chacha_20_v2_nonce_lent
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T18:38:48.730151+00:00
-- url     : https://prove2.me/theorems/fb230697-4561-57d2-aae3-2fbde054603d
-- title:
--   CRYPTO_chacha_20 with the nonce read from memory the caller lends
-- statement:
--   A contract of `CRYPTO_chacha_20(out, in, in_len, key, nonce, counter)` (`crypto/chacha/chacha.cc`, BoringSSL 18d1ab4f, compiled for AArch64), with the same judgment `internalOkAll "CRYPTO_chacha_20"` as `ChachaPolyBoringssl.internalOkAll_CRYPTO_chacha_20_v2`. The ghost is `(io, roK, key, ctr, nonce, a1, b1, a2, b2)`. It is entered with the buffers `io` (`in_len = |io.x|` input bytes at `in`, as many output bytes at `out`, in place or separate, `io.NoAlias`); the 32-byte key on its own at `key` (owned, or read-only when `roK`); `w5 = ctr`; and a stack frame of `fr "CRYPTO_chacha_20"` bytes. The caller also lends two regions, `b1` at `a1` and `b2` at `a2`, owned, and either may be empty. The 12-byte nonce is not owned: its bytes at `nonce` are those of the entry memory, and each lies in the input, in the output, or in one of the two lent regions (`ReadInside`). On return, `out` holds `chacha20_encrypt(key, ctr, nonce, in)` (RFC 8439, block counter modulo $2^{32}$), and the key, the lent regions and the frame are given back unchanged. As with every `internalOkAll` contract, only a normal return is allowed.
--
--   It differs from `CRYPTO_chacha_20_v2`'s `chacha20Spec` in two ways. The key is on its own here (no `keyIn`). The nonce may also lie in memory that the caller owns and lends to the call, as well as wholly inside the call's buffers. `CRYPTO_chacha_20` loads the nonce into registers (and its stack copy of the counter block) in its first instructions, before any store, so where the nonce lies does not matter once it can be read. `chacha20_poly1305_sealv` needs this when its second input and the nonce both lie inside the first iovec's output and the nonce straddles the input of the second `CRYPTO_chacha_20` call: the glue then lends the rest of that output (`ChachaPolyBoringssl.internalOk_chacha20_poly1305_sealv_v2_nonce_overlaps_in2`).
-- source:
--   BoringSSL commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/chacha/chacha.cc (CRYPTO_chacha_20), compiled for AArch64 in the ChaCha20-Poly1305 library

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

namespace ChachaPolyBoringssl

open Arm64 ChachaPolyBoringsslV2

theorem internalOkAll_CRYPTO_chacha_20_v2_nonce_lent :
    internalOkAll "CRYPTO_chacha_20" (fun _ _ =>
      ({ pre := fun G s0 =>
          let io := G.1
          let nonce := G.2.2.2.2.1
          let a1 := G.2.2.2.2.2.1
          let b1 := G.2.2.2.2.2.2.1
          let a2 := G.2.2.2.2.2.2.2.1
          let b2 := G.2.2.2.2.2.2.2.2
          ⌜io.NoAlias ∧ G.2.2.1.length = 32 ∧ nonce.length = 12 ∧ io.o.length = io.x.length ∧
              (s0.readReg64 .x2).toNat = io.x.length ∧ s0.readReg32 .x5 = G.2.2.2.1 ∧
              io.inp = s0.readReg64 .x1 ∧ io.out = s0.readReg64 .x0 ∧
              ReadInside s0 (s0.readReg64 .x4) nonce
                [(io.inp, io.x.length), (io.out, io.o.length), (a1, b1.length), (a2, b2.length)]⌝ ∗
            io.pre ∗ bytesIn G.2.1 (s0.readReg64 .x3) G.2.2.1 ∗ (a1 ↦ₛ b1) ∗ (a2 ↦ₛ b2) ∗
            frame s0 (fr "CRYPTO_chacha_20")
         post := fun G s0 _ =>
          let io := G.1
          io.post (chacha20Encrypt G.2.2.1 G.2.2.2.1 G.2.2.2.2.1 io.x) ∗
            bytesIn G.2.1 (s0.readReg64 .x3) G.2.2.1 ∗
            (G.2.2.2.2.2.1 ↦ₛ G.2.2.2.2.2.2.1) ∗ (G.2.2.2.2.2.2.2.1 ↦ₛ G.2.2.2.2.2.2.2.2) ∗
            frame s0 (fr "CRYPTO_chacha_20") } :
        Spec (IoBuf × Bool × List (BitVec 8) × BitVec 32 × List (BitVec 8) × BitVec 64 × List (BitVec 8) ×
          BitVec 64 × List (BitVec 8)))) := by
  sorry

end ChachaPolyBoringssl
