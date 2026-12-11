-- Prove2me | Theorems.hex_ec.hex_99.Thm_AeadNoLeaksBoringssl_publicOk_open_family_v2
-- name    : AeadNoLeaksBoringssl.publicOk_open_family_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-09T15:07:49.508176+00:00
-- url     : https://prove2.me/theorems/ec998ea2-d73e-55ae-bb04-cdea66377ba3
-- title:
--   aead.h, EVP_AEAD_CTX_openv_detached, openv, open and open_gather — openv frees its iovec copy; otherwise only the error state
-- statement:
--   For each AEAD $k$, four contracts under `publicOkV2` (bundle [`AeadNoLeaksBoringssl_SpecV2`](https://prove2.me/theorems/010cabc0-d9b3-5aab-9ed5-5f006aa8f683): `publicOk` with `EnvOkV2`, which is `EnvOk` and no GOT access to an undefined weak reference relaxed; contracts of bundle [`AeadNoLeaksBoringssl_Spec`](https://prove2.me/theorems/46115906-24b3-58aa-9aee-f3e952d429b2)): each an export, with every byte its precondition owns or reads below $2^{48}$. `EVP_AEAD_CTX_openv_detached` (`ctxOpenvDetachedSpec`), `EVP_AEAD_CTX_openv` (`ctxOpenvSpec`), `EVP_AEAD_CTX_open` (`ctxOpenSpec`) and `EVP_AEAD_CTX_open_gather` (`ctxOpenGatherSpec`), entered with a context initialised for $k$, the library state `repC` with the blocks `o`, and their buffers in the shapes of bundle [`ChachaPolyBoringssl_AeadSpecV2`](https://prove2.me/theorems/2ee4e36a-7c4a-58a2-ab23-0bcb6fc382e7) (for `openv_detached` and `openv` iovecs and AAD chunks, the nonce and each AAD chunk on its own, owned or read-only, since their contracts list no region for `inside`, as in the ChaCha20-Poly1305 mission; for `open_gather` the tag at `in_tag`, the nonce and the AD each on its own or inside `out`, which `aead.h` does not forbid): they return with the outputs holding bytes of their lengths, every other buffer, the stack arguments and the context given back unchanged, and the library's blocks grown at most by the array and the error state, the log replaying exactly from `o`'s blocks to those after (`libAfter … .grow`). Or the process ends for lack of memory, only without room for what the call requests: for `openv` with more than 16 iovecs, none overlapping its output, and lengths adding up below $2^{64}$ (`OpenvAllocates`), the copy of the iovec array ($24 n + 8$ bytes) followed by creating the error state, or the latter alone; otherwise creating the error state. The copy, when `openv` makes it, is allocated and freed within the call: the replay ends without it. The plaintexts are stated by the ChaCha20-Poly1305 mission.
--
--   Second edition: stated under `EnvOkV2` because `openv` (and `EVP_AEAD_CTX_open` through it) frees its copy through `OPENSSL_free`, whose first contract was Disproved for a placement `EnvOk` admitted (`internalOkAll_OPENSSL_malloc_free_v2` says how).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/aead.h (EVP_AEAD_CTX_openv_detached, EVP_AEAD_CTX_openv, EVP_AEAD_CTX_open, EVP_AEAD_CTX_open_gather)

import Definitions.hex_01.hex_0c.Def_AeadNoLeaksBoringssl_SpecV2

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.publicOk_open_family_v2 :
    ∀ k : ChachaPolyBoringsslV2.Kind,
      publicOkV2 "EVP_AEAD_CTX_openv_detached" (ctxOpenvDetachedSpec (fr "EVP_AEAD_CTX_openv_detached") repC k) ∧
      publicOkV2 "EVP_AEAD_CTX_openv" (ctxOpenvSpec (fr "EVP_AEAD_CTX_openv") repC k) ∧
      publicOkV2 "EVP_AEAD_CTX_open" (ctxOpenSpec (fr "EVP_AEAD_CTX_open") repC k) ∧
      publicOkV2 "EVP_AEAD_CTX_open_gather" (ctxOpenGatherSpec (fr "EVP_AEAD_CTX_open_gather") repC k) := by
  sorry
