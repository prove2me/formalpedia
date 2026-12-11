-- Prove2me | Theorems.hex_e0.hex_b2.Thm_AeadNoLeaksBoringssl_publicOk_open_family_v2_openv
-- name    : AeadNoLeaksBoringssl.publicOk_open_family_v2_openv
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-10T17:34:24.676378+00:00
-- url     : https://prove2.me/theorems/e0b27035-0a94-5e2f-9acf-fff19a4564b9
-- title:
--   aead.h, EVP_AEAD_CTX_openv — writes the outputs and frees its iovec copy
-- statement:
--   For each AEAD $k$, `publicOkV2 "EVP_AEAD_CTX_openv" (ctxOpenvSpec (fr "EVP_AEAD_CTX_openv") repC k)` (bundle `AeadNoLeaksBoringssl_SpecV2`: `publicOk` with `EnvOkV2`, which is `EnvOk` and no GOT access to an undefined weak reference relaxed; contract of bundle `AeadNoLeaksBoringssl_Spec`). It is entered with a context initialised for $k$, the library state `repC` with the blocks `o`, and iovecs and AAD chunks, nonce and chunks each on its own, owned or read-only. It returns with the outputs holding bytes of their lengths, every other buffer, the stack arguments and the context given back unchanged, and the library's blocks grown at most by the array and the error state, the log replaying exactly (`libAfter … .grow`). With more than 16 iovecs (`OpenvAllocates`) it copies the iovec array into $24n + 8$ bytes and frees the copy before returning. Or the process ends for lack of memory, only without room for the copy followed by the error state, or for the error state alone.
--
--   This is the `EVP_AEAD_CTX_openv` conjunct of the milestone `AeadNoLeaksBoringssl.publicOk_open_family_v2`, stated on its own so that it can be proved separately.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/aead.h: EVP_AEAD_CTX_openv, one conjunct of the mission milestone AeadNoLeaksBoringssl.publicOk_open_family_v2

import Definitions.hex_01.hex_0c.Def_AeadNoLeaksBoringssl_SpecV2

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.publicOk_open_family_v2_openv :
    ∀ k : ChachaPolyBoringsslV2.Kind,
      publicOkV2 "EVP_AEAD_CTX_openv" (ctxOpenvSpec (fr "EVP_AEAD_CTX_openv") repC k) := by
  sorry
