-- Prove2me | Theorems.hex_ed.hex_01.Thm_AesGcmDebianCt_ctOk_armv8_aes_gcm_provider_table_v2
-- name    : AesGcmDebianCt.ctOk_armv8_aes_gcm_provider_table_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T08:52:11.854424+00:00
-- url     : https://prove2.me/theorems/ed01e29e-48ec-5f2e-9000-4e04067cbacf
-- title:
--   cipher_aes_gcm_hw_armv8.inc, the table armv8_aes_gcm — every entry is constant-time in keys, IVs, AAD, data and tags (Debian's OpenSSL, AArch64; one_shot's failure exits corrected)
-- statement:
--   This is `ctOk_armv8_aes_gcm_provider_table` with one change, in the post-condition of `ossl_gcm_one_shot`: the published statement asks for `taglen` 16 on every return, but `ossl_gcm_one_shot` returns before setting it when the AAD or cipher update fails (`ciphercommon_gcm_hw.c`, lines 50–68, sheet 9), which the precondition allows; here the parameter bytes may instead come back unchanged (bundle `AesGcmDebianCt_OneShotExits`).
--
--   The six functions of OpenSSL's provider table `armv8_aes_gcm`, in Debian's AArch64 objects of OpenSSL 3.5.9 linked as `opensslDebianAesGcmCtLib` (unmodified), are constant-time at a call, as a conjunction (bundles `AesGcmDebianCt_Calls` and `AesGcmDebianCt_OneShotExits`, with the preconditions and public data of bundle `AesGcmDebianCt_Spec`). Its first conjunct identifies the table: under every placement `pl`, the first 48 bytes of the data object `.data.rel.ro` of `cipher_aes_gcm_hw.o` (the library's data object `libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro`, at `tableAddr pl`), with its relocations applied (`patchedData`), are the six little-endian 64-bit addresses of `armv8_aes_gcm_initkey`, `ossl_gcm_setiv`, `ossl_gcm_aad_update`, `generic_aes_gcm_cipher_update`, `ossl_gcm_cipher_final` and `ossl_gcm_one_shot`, in this order, which are the six fields `setkey`, `setiv`, `aadupdate`, `cipherupdate`, `cipherfinal`, `oneshot` of `PROV_GCM_HW` (`ciphercommon_gcm.h`, lines 90–97, sheet 23). The other six conjuncts are relational call contracts (`ctCallOk`, `ctPublicCallOk`), each under every placement and hook table with `EnvOk`:
--   - `armv8_aes_gcm_initkey(ctx, key, keylen)` (`static`, so `ctCallOk`), 3 argument registers, with `provInitkeyPre`, `provInitkeyPub` and `provInitkeyPost`;
--   - `ossl_gcm_setiv(ctx, iv, ivlen)` with `provBytesPre 96` and `provBytesPost 96`, and `ossl_gcm_aad_update(ctx, aad, aad_len)` with `provBytesPre 80` and `provBytesPost 80`, 3 argument registers each, both with `provBytesPub`;
--   - `generic_aes_gcm_cipher_update(ctx, in, len, out)` (`static`), 4, with `provUpdatePre`, `provUpdatePub` and `provUpdatePost` (exactly this mission's milestone on the update);
--   - `ossl_gcm_cipher_final(ctx, tag)`, 2, with `provFinalPre`, `provFinalPub` and `provFinalPost`;
--   - `ossl_gcm_one_shot(ctx, aad, aad_len, in, in_len, out, tag, tag_len)`, 8, with `provOneShotPre`, `provOneShotPub` and `provOneShotExitsPost` (bundle `AesGcmDebianCt_OneShotExits`).
--
--   For each function: take two states at its entry, running, with the code loaded, the same 16-byte-aligned stack pointer, the same return address in `x30` and the same argument registers (as many as listed), so the same pointers and lengths; every other register, the vector registers and the flags may differ. Suppose the memory of each holds, separately from an arbitrary frame of its own and with the library's data objects in their initial state, the precondition for its own ghost value, and that the two ghost values are related by the public-data relation. Then the two runs, followed past the return into whatever code runs next, are observationally equivalent (the same observations, and they stop together, under any two stopping conditions that agree on states with equal program counter, stack pointer and status) provided they are so from any two return states (`Ret`: at the entry `x30` with the entry stack pointer, running, the code loaded, `x19`–`x29` as at entry) that meet the function's post-condition. Each post gives back, in each run, the memory the precondition owned, with the library's data objects and the caller's frame:
--   - `initkey`: the same return value in the two runs; 88 parameter bytes with the `enc` bit and `taglen` as at entry, the engine (`provEng`, so `EngOk`) with the same public engine bytes in the two runs, the key bytes and the capability word unchanged, the frame;
--   - `setiv`, `aad_update`: the same return value in the two runs; the engine with the same public engine bytes in the two runs, the IV or AAD unchanged, the frame;
--   - `cipher_update`: the same return value in the two runs; the parameter bytes unchanged, the engine with the same public engine bytes in the two runs, `len` bytes written at `out` (at `in` in place) and the input unchanged, the capability word, the frame;
--   - `cipher_final`: 88 parameter bytes with the `enc` bit as at entry and `taglen` 16 when encrypting (the function sets it), unchanged when decrypting, the engine with the same public engine bytes in the two runs, 16 bytes written at `tag` when encrypting and the received tag unchanged when decrypting (`finalTagBack`), the frame; nothing about the return value (the verdict when decrypting);
--   - `one_shot`: 88 parameter bytes with the `enc` bit as at entry and either `taglen` 16 (the function sets it to `GCM_TAG_MAX_SIZE`; `tag_len` is not used) or all 88 bytes as at entry (when the AAD or cipher update fails, the function returns before that store), `libctx` and `hw` unchanged, the engine with the same public engine bytes in the two runs, the AAD and the input unchanged, `in_len` bytes written at `out`, 16 at `tag`, the capability word, the frame (`oneShotBackExits`); nothing about the return value (the verdict when decrypting).
--
--   The preconditions. In the provider context, they own the 88 parameter bytes, the 712 engine bytes at `ctx + 248` (the `GCM128_CONTEXT`, `ctr` and the `AES_KEY`) and, for the one-shot, `libctx` and `hw` at `ctx + 232`:
--   - `initkey`: parameter and engine bytes with any contents, the 16, 24 or 32 key bytes at a nonzero `key` (`keylen` their number), `ctx + 704` nonzero, the capability word readable with `CapOk`, a 4176-byte frame. Public: whether the key is read-only, the capability word and its GOT target. The key and every context byte are secret.
--   - The others: engine bytes with `EngOk` (the context's function pointers those of the ARMv8 code, `key` at `ctx + 704`, `mres` $< 48$, `ares` $< 16$, `ctr` one of the two counter-mode routines, the round count 10, 12 or 14). Public: `engPubBytes` (the AAD and message lengths, `funcs.ghash`, `funcs.gmult`, `mres`, `ares`, `block`, `key`, `ctr`, the round count).
--   - `setiv`, `aad_update`: the IV or AAD bytes (read-only or owned, public which); frames 96 and 80.
--   - `cipher_update`: the parameter bytes (the `enc` bit public), the data at `in` (at most $2^{36}$ bytes, GCM's message limit; `NoSignedWrap`: not crossing $2^{63}$ with its start read as a signed number) and `out` (the buffer mode public), the capability word with `CapOk` (public, as its GOT target), a 368-byte frame.
--   - `cipher_final`: the parameter bytes (`enc` and `taglen` public), a 4256-byte frame and, when encrypting, 16 owned bytes at `tag`; when decrypting with a nonzero `tag` and `taglen` $\le 16$, the `taglen` received tag bytes (read-only or owned, public which).
--   - `one_shot`: the parameter bytes (`enc` public), `libctx` and `hw` with `hw` the address of the table `armv8_aes_gcm`, the AAD (read-only or owned, public which), the data at `in` (at most $2^{36}$ bytes; `NoSignedWrap`) and `out` (buffer mode public), 16 owned bytes at `tag`, the capability word with `CapOk` (public, as its GOT target), a 4320-byte frame.
--
--   Secret everywhere: the key and its round keys, the IV, the AAD, the plaintext and ciphertext, the tag and the decryption verdict, every other context byte, and the stack frame's contents. No functional invariant is assumed.
--
--   The table, `cipher_aes_gcm_hw_armv8.inc`, lines 96–103 (sheet 12): “static const PROV_GCM_HW armv8_aes_gcm = { armv8_aes_gcm_initkey, ossl_gcm_setiv, ossl_gcm_aad_update, generic_aes_gcm_cipher_update, ossl_gcm_cipher_final, ossl_gcm_one_shot };”. The claim is this mission's own: OpenSSL's Security Policy, Threat Model (sheet 1), says “Certain threats are currently considered outside of the scope of the OpenSSL threat model. Accordingly, we do not consider OpenSSL secure against the following classes of attacks:”, the first being “same physical system side channel”.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), providers/implementations/ciphers/cipher_aes_gcm_hw_armv8.inc lines 79-103 (armv8_aes_gcm_initkey and the table armv8_aes_gcm), cipher_aes_gcm_hw.c and ciphercommon_gcm_hw.c, against the threat class "same physical system side channel" of OpenSSL Security Policy, Threat Model (https://openssl-library.org/policies/general/security-policy/, fetched 2026-11-28)

import Definitions.hex_36.hex_22.Def_AesGcmDebianCt_OneShotExits

namespace AesGcmDebianCt

open Arm64 Arm64.Obj

theorem ctOk_armv8_aes_gcm_provider_table_v2 :
    (∀ pl : Placement,
      (lib.data.find? (·.sym == "libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro")).map
          (fun d => (lib.patchedData pl d).take 48) =
        some (["armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]", "ossl_gcm_setiv",
          "ossl_gcm_aad_update", "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]",
          "ossl_gcm_cipher_final", "ossl_gcm_one_shot"].flatMap fun f => bytesLE 8 (lib.fnAddr pl f))) ∧
    ctCallOk "armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]" 3 provInitkeyPre
      provInitkeyPub provInitkeyPost ∧
    ctPublicCallOk "ossl_gcm_setiv" 3 (provBytesPre 96) provBytesPub (provBytesPost 96) ∧
    ctPublicCallOk "ossl_gcm_aad_update" 3 (provBytesPre 80) provBytesPub (provBytesPost 80) ∧
    ctCallOk "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]" 4 provUpdatePre
      provUpdatePub provUpdatePost ∧
    ctPublicCallOk "ossl_gcm_cipher_final" 2 provFinalPre provFinalPub provFinalPost ∧
    ctPublicCallOk "ossl_gcm_one_shot" 8 provOneShotPre provOneShotPub provOneShotExitsPost := by
  sorry

end AesGcmDebianCt
