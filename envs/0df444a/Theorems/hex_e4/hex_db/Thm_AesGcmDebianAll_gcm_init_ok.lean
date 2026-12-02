-- Prove2me | Theorems.hex_e4.hex_db.Thm_AesGcmDebianAll_gcm_init_ok
-- name    : AesGcmDebianAll.gcm_init_ok
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:06:57.22319+00:00
-- url     : https://prove2.me/theorems/e4db4494-df76-5b38-b111-8c647f3e9d6e
-- title:
--   CRYPTO_gcm128_init leaves a context representing the keyed state, for every configuration
-- statement:
--   `CRYPTO_gcm128_init(ctx, key, block)` of Debian's AArch64 `gcm128.o` meets `gcmInitSpec 4144 gcmRepAll`: from 448 owned bytes at `ctx`, an `AES_KEY` of $key$ in the format of the implementation `impl`, `block` the address of its block function, a capability word $cap$ with `CapSound`, and a CPU running the configuration $\langle impl, \text{bit 5 of } cap \rangle$ (4144-byte stack frame), it returns with the context representing the state holding only the key. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmAllLib`, and for every CPU, every placement and hook table with `EnvOk`, the placed function meets the contract on the semantics with CPU features (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's read-only data lent to the call (bundle `AesGcmDebianAll_Spec`). The context representation is `gcmRepAll` (bundle `AesGcmDebianAll_GcmRep`), over every configuration `cfg` (AES implementation and GHASH implementation).
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function CRYPTO_gcm128_init of the compiled object libcrypto-lib-gcm128.o (Debian OpenSSL 3.5.9, arm64)

import Definitions.hex_19.hex_05.Def_AesGcmDebianAll_GcmRep

namespace AesGcmDebianAll

theorem gcm_init_ok :
    publicOk "CRYPTO_gcm128_init" (gcmInitSpec 4144 gcmRepAll) := by
  sorry

end AesGcmDebianAll
