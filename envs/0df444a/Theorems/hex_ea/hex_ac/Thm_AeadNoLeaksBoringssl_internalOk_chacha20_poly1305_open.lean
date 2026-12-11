-- Prove2me | Theorems.hex_ea.hex_ac.Thm_AeadNoLeaksBoringssl_internalOk_chacha20_poly1305_open
-- name    : AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_open
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T00:20:55.794833+00:00
-- url     : https://prove2.me/theorems/eaacb205-20e7-5167-8dbc-9f4d9f1a8f5e
-- title:
--   chacha20_poly1305_armv8.pl, chacha20_poly1305_open — the assembly kernel, trace unchanged
-- statement:
--   `internalOk "chacha20_poly1305_open" (fun _ _ => (kernelOpenSpec (fr "chacha20_poly1305_open")).keepsTrace)` (bundle `ChachaPolyBoringssl_AeadSpecV2`): given the ciphertext at `in`, the output region at `out`, the associated data and the 48-byte `data` block (key, counter 0, nonce), it writes the plaintext in the first `len` bytes at `out` and RFC 8439's tag in the first 16 bytes of `data`; the rest of the region is kept and the associated data may lie on its own or inside the output region. As `internalOk` it assumes every byte owned or read lies below $2^{48}$.
--
--   `keepsTrace` (bundle `Libc_AllocLog`) adds one clause to the postcondition: the execution trace on return is the trace on entry, so the function makes no allocation. Otherwise the contract is the one of the ChaCha20-Poly1305 mission, under this mission's environment condition `EnvOk` (bundle `AeadNoLeaksBoringssl_Spec`).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/cipher/asm/chacha20_poly1305_armv8.pl: chacha20_poly1305_open

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (kernelOpenSpec)

theorem AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_open :
    internalOk "chacha20_poly1305_open"
      (fun _ _ => (kernelOpenSpec (fr "chacha20_poly1305_open")).keepsTrace) := by
  sorry
