-- Prove2me | Theorems.hex_fc.hex_23.Thm_ChachaPolyBoringssl_internalOkAll_CRYPTO_memcmp_v2
-- name    : ChachaPolyBoringssl.internalOkAll_CRYPTO_memcmp_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T15:23:46.060735+00:00
-- url     : https://prove2.me/theorems/fc23eb3f-0138-5150-a12c-16e782ea33b7
-- title:
--   mem.h, CRYPTO_memcmp — returns zero iff the two byte strings are equal
-- statement:
--   Total correctness of `CRYPTO_memcmp(a, b, len)` (`x0`–`x2`) under `internalOkAll` with `memcmpSpec` (bundle `ChachaPolyBoringssl_AeadSpecV2`): for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition, at any address, it returns with the postcondition and the stack pointer and callee-saved registers restored. It uses no stack. Ghost: the two byte strings $as$, $bs$.
--   - **Before:** `len` $= |as| = |bs|$, the bytes $as$ at `a` and $bs$ at `b`, each owned or read-only (the two may be the same memory when both are read-only).
--   - **After:** `w0` $= 0$ exactly when $as = bs$; both handed back.
--
--   The value only: the header's timing sentence (“independent of the contents”) is not stated, since the model has values and no time. The function is declared in the public header `include/openssl/mem.h` and kept, not exported, by the static link.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/mem.cc (CRYPTO_memcmp)

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem ChachaPolyBoringssl.internalOkAll_CRYPTO_memcmp_v2 :
    internalOkAll "CRYPTO_memcmp" (fun _ _ => memcmpSpec) := by
  sorry
