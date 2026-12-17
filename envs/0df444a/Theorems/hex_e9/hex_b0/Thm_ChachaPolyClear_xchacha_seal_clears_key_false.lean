-- Prove2me | Theorems.hex_e9.hex_b0.Thm_ChachaPolyClear_xchacha_seal_clears_key_false
-- name    : ChachaPolyClear.xchacha_seal_clears_key_false
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T16:21:44.428699+00:00
-- url     : https://prove2.me/theorems/e9b032c8-ebf4-560c-beb0-3bf29af5dba4
-- title:
--   XChaCha20-Poly1305 EVP_AEAD_CTX_seal leaves key-dependent bytes in memory (the HChaCha20 subkey stays on the stack)
-- statement:
--   The negation of `ChachaPolyClear.xchacha_seal_clears_key`, with the same text under `¬`: it is not the case that every two `EVP_AEAD_CTX_seal` calls entered as that statement describes, with contexts that differ only in their keys, return with equal memory outside `out` and `*out_len`.
--
--   It is published separately so that its proof, a lockstep symbolic execution of the two runs too large for one submission, can be split into published pieces. The disproof of `xchacha_seal_clears_key` then imports this theorem.
--
--   The counterexample: two seal calls with keys $k_1(i) = i + 1$ and $k_2(i) = i + 101$, a zero 24-byte nonce, `in = out`, `in_len = 0` and no AD. `aead_xchacha20_poly1305_sealv` (`crypto/cipher/e_chacha20poly1305.cc`) derives the HChaCha20 subkey `derived_key[32]` into its stack frame and returns without cleansing it. After the call, the 32 bytes at the seal call's entry stack pointer minus `0x140` (the method's entry stack pointer minus `0x80`) hold `HChaCha20(key, nonce[0..16))`, which differs between the two runs.
--
--   The proof uses the published contracts `ChachaPolyCt.hchachaOk` (`CRYPTO_hchacha20`), `ChachaPolyCt.kernelSealOk` (the assembly kernel `chacha20_poly1305_seal`) and `ChachaPolyCt.memOk` (musl's `memcpy`).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), linked with musl 1.2.5 into the AArch64 executable ChachaPolyCt.scriptElf, crypto/cipher/e_chacha20poly1305.cc, aead_xchacha20_poly1305_sealv via EVP_AEAD_CTX_seal: the negation of xchacha_seal_clears_key (the HChaCha20 subkey derived_key is left on the stack)

import Definitions.hex_a3.hex_b7.Def_ChachaPolyClear_Call

open Arm64 ChachaPolyCt ChachaPolyClear

theorem ChachaPolyClear.xchacha_seal_clears_key_false :
    ¬ (∀ (s₁ s₂ : State) (k₁ k₂ : List (BitVec 8)),
    CallEntry sealAddr 32768 s₁ → CallEntry sealAddr 32768 s₂ →
    SealArgsOk 32768 s₁ → SealArgsOk 32768 s₂ →
    XChachaCtxAt (s₁.regs.read 0) k₁ s₁ → XChachaCtxAt (s₂.regs.read 0) k₂ s₂ →
    Arm64Ct.LowEq (Secrets.memOnly (CtxKey (s₁.regs.read 0))) s₁ s₂ →
    ∀ s₁' s₂' tr₁ tr₂,
      Arm64Ct.RunTo Program.linux (Arm64Ct.CallStop s₁) s₁ s₁' tr₁ →
      Arm64Ct.RunTo Program.linux (Arm64Ct.CallStop s₂) s₂ s₂' tr₂ →
      ClearedExcept (fun a => InRange (s₁.regs.read 1) (s₁.regs.read 3).toNat a ∨
        InRange (s₁.regs.read 2) 8 a) s₁' s₂') := by
  sorry
