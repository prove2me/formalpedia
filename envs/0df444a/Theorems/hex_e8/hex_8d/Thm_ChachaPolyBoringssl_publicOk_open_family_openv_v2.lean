-- Prove2me | Theorems.hex_e8.hex_8d.Thm_ChachaPolyBoringssl_publicOk_open_family_openv_v2
-- name    : ChachaPolyBoringssl.publicOk_open_family_openv_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T16:49:55.113407+00:00
-- url     : https://prove2.me/theorems/e88dfdda-387c-529b-b33e-fa1380118f46
-- title:
--   aead.h, EVP_AEAD_CTX_openv — decrypts exactly when the RFC 8439 tag matches, or fails with zeroed outputs (the openv conjunct of publicOk_open_family_v2)
-- statement:
--   The second conjunct of `ChachaPolyBoringssl.publicOk_open_family_v2` (id 63b6368c-2907-5b6f-82d4-2eab3af1288b), stated on its own: for each AEAD $k \in \{$`.chacha`, `.xchacha`$\}$, the export `EVP_AEAD_CTX_openv` meets `ctxOpenvSpec (fr "EVP_AEAD_CTX_openv") repC k` under `publicOk` (bundle `ChachaPolyBoringssl_AeadSpecV2`). That statement's description of the contract applies verbatim: the concatenated inputs of the iovecs are a ciphertext followed by a `tl`-byte tag. On success the function decrypts into the outputs and writes the ciphertext length at `out_total_bytes`. Otherwise (`ctxOpenvErr`) it returns 0 with every output zeroed, 0 at `out_total_bytes`, and the error pushed. With more than 16 iovecs the iovec array is copied to the heap, which may fail for an unreliable C library (`ERR_R_MALLOC_FAILURE`) or end the process for lack of memory.
--
--   It is published separately so that the proof of `publicOk_open_family_v2` can be split into pieces small enough for the verifier: `publicOk_open_family_v2` follows from this statement and `publicOk_open_family_detached_open_gather_v2` by pairing their conjuncts.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/aead.h, EVP_AEAD_CTX_openv; the second conjunct of ChachaPolyBoringssl.publicOk_open_family_v2 (bundle ChachaPolyBoringssl_AeadSpecV2)

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem ChachaPolyBoringssl.publicOk_open_family_openv_v2 :
    ∀ k : Kind,
      publicOk "EVP_AEAD_CTX_openv" (ctxOpenvSpec (fr "EVP_AEAD_CTX_openv") repC k) := by
  sorry
