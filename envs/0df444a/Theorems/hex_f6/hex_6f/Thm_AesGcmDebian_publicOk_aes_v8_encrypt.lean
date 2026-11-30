-- Prove2me | Theorems.hex_f6.hex_6f.Thm_AesGcmDebian_publicOk_aes_v8_encrypt
-- name    : AesGcmDebian.publicOk_aes_v8_encrypt
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T16:26:22.605595+00:00
-- url     : https://prove2.me/theorems/f66fc09d-8fe3-58bd-ac2a-e8a6b71e6181
-- title:
--   FIPS 197 §5.1 — aes_v8_encrypt computes Cipher() on one block
-- statement:
--   Total correctness of the exported function `aes_v8_encrypt(in, out, key)` (`x0`, `x1`, `x2`) in Debian's AArch64 object code of OpenSSL's `aesv8-armx.pl`, under the contract `encryptSpec`, `publicOk` (bundle `AesGcmDebian_Spec`): for every placement of `opensslDebianAesGcmLib` and every hook table with `EnvOk`, at the function's address, for every frame and every entry state satisfying the precondition, execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's data objects lent and handed back unchanged. Ghost $(io, roK, key, ks, p, o)$.
--   - **Before:** `KeySchedOk key ks`, with $ks$ at `key` (owned or read-only); the 16-byte block $p$ at `in` and 16 bytes $o$ at `out`, either in place (`in = out`) or in separate buffers with $p$ owned or read-only. No stack.
--   - **After:** `Fips197.encrypt key p`, the AES encryption of $p$ under `key`, at `out` (at `in` in place); $p$ in a separate buffer and $ks$ handed back.
-- source:
--   NIST, Advanced Encryption Standard (AES), FIPS 197, updated May 9, 2023 (https://doi.org/10.6028/NIST.FIPS.197-upd1), §5.1, Cipher() (p. 12), implemented by aes_v8_encrypt of crypto/aes/asm/aesv8-armx.pl in Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a

import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

namespace AesGcmDebian

theorem publicOk_aes_v8_encrypt :
    publicOk "aes_v8_encrypt" (fun _ => encryptSpec) := by
  sorry

end AesGcmDebian
