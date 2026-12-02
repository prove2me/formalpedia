-- Prove2me | Theorems.hex_dc.hex_9a.Thm_AesGcmDebianAll_gcm_tag_ok
-- name    : AesGcmDebianAll.gcm_tag_ok
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:06:57.732159+00:00
-- url     : https://prove2.me/theorems/dc9a6210-bcd7-56cd-bfb3-3ae36fd37955
-- title:
--   CRYPTO_gcm128_tag writes the tag and returns to the keyed state, for every configuration
-- statement:
--   `CRYPTO_gcm128_tag(ctx, tag, len)` meets `gcmTagSpec 4224 gcmRepAll`: from a represented state with an IV it writes the first $\min(len, 16)$ bytes of the tag block of the message to `tag` and leaves the context representing the keyed state. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmAllLib`, and for every CPU, every placement and hook table with `EnvOk`, the placed function meets the contract on the semantics with CPU features (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's read-only data lent to the call (bundle `AesGcmDebianAll_Spec`). The context representation is `gcmRepAll` (bundle `AesGcmDebianAll_GcmRep`), over every configuration `cfg` (AES implementation and GHASH implementation).
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function CRYPTO_gcm128_tag of the compiled object libcrypto-lib-gcm128.o (Debian OpenSSL 3.5.9, arm64)

import Definitions.hex_19.hex_05.Def_AesGcmDebianAll_GcmRep

namespace AesGcmDebianAll

theorem gcm_tag_ok :
    publicOk "CRYPTO_gcm128_tag" (gcmTagSpec 4224 gcmRepAll) := by
  sorry

end AesGcmDebianAll
