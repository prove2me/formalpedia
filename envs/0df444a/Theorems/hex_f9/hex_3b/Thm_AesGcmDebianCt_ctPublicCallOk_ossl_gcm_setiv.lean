-- Prove2me | Theorems.hex_f9.hex_3b.Thm_AesGcmDebianCt_ctPublicCallOk_ossl_gcm_setiv
-- name    : AesGcmDebianCt.ctPublicCallOk_ossl_gcm_setiv
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T09:08:09.953114+00:00
-- url     : https://prove2.me/theorems/f93b443d-3d1b-57ba-b1d4-cabd79061c27
-- title:
--   ossl_gcm_setiv is constant-time at a call (Debian's OpenSSL, AArch64)
-- statement:
--   The exported function `ossl_gcm_setiv(ctx, iv, ivlen)` of Debian's AArch64 `ciphercommon_gcm_hw.o` (OpenSSL 3.5.9), in the library `opensslDebianAesGcmCtLib`, meets the relational call contract `ctPublicCallOk` with 3 argument registers, precondition `provBytesPre 96`, public relation `provBytesPub` and post-condition `provBytesPost 96` (bundles `AesGcmDebianCt_Calls` and `AesGcmDebianCt_Spec`). This is exactly the third conjunct of the goal `AesGcmDebianCt.ctOk_armv8_aes_gcm_provider_table_v2`, published on its own so that the goal's proof can be split.
--
--   `ctPublicCallOk` is `ctCallOk` with the name required to be one of the library's exported symbols. `ctCallOk`: under every placement and hook table with `EnvOk`, take two states at the function's entry, running, with the code loaded, the same 16-byte-aligned stack pointer, the same return address in `x30` and the same first 3 argument registers; every other register, the vector registers and the flags may differ. If the memory of each holds, separately from an arbitrary frame of its own and with the library's data objects in their initial state, the precondition for its own ghost value, and the two ghost values are related by the public relation, then the two runs, followed past the return into whatever code runs next, are observationally equivalent, provided they are so from any two return states (at the entry `x30` with the entry stack pointer, running, the code loaded, `x19`–`x29` as at entry) that meet the post-condition.
--
--   Precondition: the 712 engine bytes at `ctx + 248` with `EngOk`, the IV bytes at `iv` (read-only or owned, public which), a 96-byte frame. Public: `engPubBytes` of the engine bytes. Post: the same `x0` in the two runs; the engine with the same public engine bytes in the two runs, the IV unchanged, the frame.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), providers/implementations/ciphers/ciphercommon_gcm_hw.c (ossl_gcm_setiv), a conjunct of AesGcmDebianCt.ctOk_armv8_aes_gcm_provider_table_v2

import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls

namespace AesGcmDebianCt

open Arm64 Arm64.Obj

theorem ctPublicCallOk_ossl_gcm_setiv :
    ctPublicCallOk "ossl_gcm_setiv" 3 (provBytesPre 96) provBytesPub (provBytesPost 96) := by
  sorry

end AesGcmDebianCt
