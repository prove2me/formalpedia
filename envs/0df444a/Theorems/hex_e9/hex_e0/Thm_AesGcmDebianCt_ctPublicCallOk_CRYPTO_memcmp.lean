-- Prove2me | Theorems.hex_e9.hex_e0.Thm_AesGcmDebianCt_ctPublicCallOk_CRYPTO_memcmp
-- name    : AesGcmDebianCt.ctPublicCallOk_CRYPTO_memcmp
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T23:38:18.886323+00:00
-- url     : https://prove2.me/theorems/e9e034e8-63a3-4d79-8a10-a8fba0234c9f
-- title:
--   arm64cpuid.pl, CRYPTO_memcmp — constant time in the bytes compared (Debian's OpenSSL, AArch64)
-- statement:
--   The exported function `CRYPTO_memcmp(a, b, len)` (`x0`–`x2`) of `opensslDebianAesGcmCtLib` (Debian's AArch64 object `libcrypto-lib-arm64cpuid.o` of OpenSSL 3.5.9, unmodified, linked with the AES-GCM objects) is constant-time at a call: `ctPublicCallOk "CRYPTO_memcmp" 3 memcmpPre memcmpPub memcmpPost` (bundle `AesGcmDebianCt_Calls`, with the preconditions and public data of bundle `AesGcmDebianCt_Spec`), under every placement and hook table with `EnvOk`.
--
--   In detail: take two states at the function's entry, running, with the code loaded, the same 16-byte-aligned stack pointer, the same return address in `x30` and the same argument registers `x0`–`x2`, so the same `a`, `b` and `len`; every other register, the vector registers and the flags may differ. Suppose the memory of each holds, separately from an arbitrary frame of its own and with the library's data objects in their initial state, `memcmpPre` for its own ghost value $(roA, roB, x, y)$: the `len` bytes $x$ at `a` and $y$ at `b`, each owned or read-only by $roA$, $roB$. Suppose the two ghost values agree on $roA$ and $roB$. Then the two runs, followed past the return into whatever code runs next, are observationally equivalent (the same observations, and they stop together, under any two stopping conditions that agree on states with equal program counter, stack pointer and status) provided they are so from any two return states (`Ret`: at the entry `x30` with the entry stack pointer, running, the code loaded, `x19`–`x29` as at entry) that meet `memcmpPost`: both byte strings unchanged (the result is secret), in each run with the library's data objects in their initial state and the caller's frame. This holds whatever the bytes compared, and in particular whether they are equal. No stack is used.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/arm64cpuid.pl lines 171-203 (CRYPTO_memcmp)

import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls

namespace AesGcmDebianCt

theorem ctPublicCallOk_CRYPTO_memcmp :
    ctPublicCallOk "CRYPTO_memcmp" 3 memcmpPre memcmpPub memcmpPost := by
  sorry

end AesGcmDebianCt
