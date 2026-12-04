-- Prove2me | Theorems.hex_f7.hex_1d.Thm_ChachaPolyBoringssl_publicOkAll_queries_v2
-- name    : ChachaPolyBoringssl.publicOkAll_queries_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T15:27:15.791982+00:00
-- url     : https://prove2.me/theorems/f71d2ced-6c64-57cb-ba6a-d4dc403b8dbf
-- title:
--   aead.h, the queries — the method tables, their lengths, the context's AEAD, get_iv and tag_len
-- statement:
--   For each AEAD $k \in \{$`.chacha`, `.xchacha`$\}$, eight exports meet their contracts under `publicOkAll` (bundle `ChachaPolyBoringssl_AeadSpecV2`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition, at any address, each returns with its postcondition, the stack pointer and callee-saved registers restored and the frame untouched (`get_iv`, and `tag_len` when it fails, may also end the process for lack of memory on a thread that has no error state yet, $q$ = `none`). The error state $q$ is `none` while the calling thread has none and `some` of its queue once it exists (`ErrQ`). $k$'s table is the address of its `EVP_AEAD` method table under the placement (`Kind.table`).
--   - `EVP_aead_chacha20_poly1305()` for `.chacha`, `EVP_aead_xchacha20_poly1305()` for `.xchacha` (`getAeadSpec`, no stack, no precondition): returns $k$'s table in `x0`.
--   - `EVP_AEAD_key_length`, `EVP_AEAD_nonce_length`, `EVP_AEAD_max_overhead`, `EVP_AEAD_max_tag_len` (`aeadQuerySpec`, no stack): from `x0` $=$ $k$'s table, they return in `x0` respectively $32$, `k.nonceLen` ($12$ for `.chacha`, $24$ for `.xchacha`), $16$, $16$.
--   - `EVP_AEAD_CTX_aead(ctx)` (`ctxAeadSpec`, no stack), ghost 576 bytes $c$: from $c$ at `ctx` (owned or read-only, any content), it returns in `x0` the little-endian value of the first 8 bytes of $c$ (the `aead` pointer) and hands $c$ back.
--   - `EVP_AEAD_CTX_get_iv(ctx, out_iv, out_len)` (`ctxGetIvSpec`, frame 4,272 bytes), ghost the context and $q$: **Before:** 576 bytes $c$ at `ctx` (owned or read-only) with `CtxOk env.pl k key tl c` (the `aead` pointer $k$'s table, `state[0..32)` the 32-byte key, the `tag_len` byte $tl$, $1 \le tl \le 16$); `libState repC env q`. **Fails** always: `w0` $= 0$, $c$ handed back, `ERR_R_SHOULD_NOT_HAVE_BEEN_CALLED` (`ERR_LIB_CIPHER`) pushed (`libPushed repC env q`).
--   - `EVP_AEAD_CTX_tag_len(ctx, out_tag_len, in_len, extra_in_len)` (`ctxTagLenSpec`, frame 4,288 bytes), ghost the context, 8 bytes, $q$: **Before:** the context as for `get_iv`; 8 owned bytes at `out_tag_len`; `libState repC env q`. **After:** with $s$ = `extra_in_len` $+ tl$: if $s < 2^{64}$, `w0` $= 1$, $s$ (8 bytes, little-endian) at `out_tag_len`, the error state still $q$. **Fails** when $s \ge 2^{64}$: `w0` $= 0$, 8 zero bytes at `out_tag_len`, `ERR_R_OVERFLOW` (`ERR_LIB_CIPHER`) pushed. `in_len` is unconstrained.
--
--   The two AEADs have no `get_iv` method, so `EVP_AEAD_CTX_get_iv` always fails; the contract does not own `out_iv` or `out_len`, so the call writes neither.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/aead.h (EVP_aead_chacha20_poly1305, EVP_aead_xchacha20_poly1305, EVP_AEAD_key_length, EVP_AEAD_nonce_length, EVP_AEAD_max_overhead, EVP_AEAD_max_tag_len, EVP_AEAD_CTX_aead, EVP_AEAD_CTX_get_iv, EVP_AEAD_CTX_tag_len)

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem ChachaPolyBoringssl.publicOkAll_queries_v2 :
    ∀ k : Kind,
      publicOkAll (match k with | .chacha => "EVP_aead_chacha20_poly1305" | .xchacha => "EVP_aead_xchacha20_poly1305")
        (getAeadSpec k) ∧
      publicOkAll "EVP_AEAD_key_length" (aeadQuerySpec k 32) ∧
      publicOkAll "EVP_AEAD_nonce_length" (aeadQuerySpec k k.nonceLen) ∧
      publicOkAll "EVP_AEAD_max_overhead" (aeadQuerySpec k 16) ∧
      publicOkAll "EVP_AEAD_max_tag_len" (aeadQuerySpec k 16) ∧
      publicOkAll "EVP_AEAD_CTX_aead" ctxAeadSpec ∧
      publicOkAll "EVP_AEAD_CTX_get_iv" (ctxGetIvSpec (fr "EVP_AEAD_CTX_get_iv") repC k) ∧
      publicOkAll "EVP_AEAD_CTX_tag_len" (ctxTagLenSpec (fr "EVP_AEAD_CTX_tag_len") repC k) := by
  sorry
