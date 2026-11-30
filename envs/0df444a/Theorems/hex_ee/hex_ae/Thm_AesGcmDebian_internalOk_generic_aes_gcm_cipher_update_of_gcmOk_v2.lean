-- Prove2me | Theorems.hex_ee.hex_ae.Thm_AesGcmDebian_internalOk_generic_aes_gcm_cipher_update_of_gcmOk_v2
-- name    : AesGcmDebian.internalOk_generic_aes_gcm_cipher_update_of_gcmOk_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T11:54:09.144114+00:00
-- url     : https://prove2.me/theorems/eeae9ed5-a8a8-511b-b668-6ca1ffe044d4
-- title:
--   cipher_aes_gcm_hw.c, generic_aes_gcm_cipher_update — encrypts or decrypts any piece of the message through gcm128 and the bulk kernels, for every representation meeting the gcm128 contracts
-- statement:
--   For every representation `Rep : GcmRep` of `GCM128_CONTEXT` with `GcmOk Rep` (the contracts of the `gcm128` milestone), total correctness of the provider's `static` function `generic_aes_gcm_cipher_update(ctx, in, len, out)` (`x0`–`x3`) in Debian's AArch64 object code of OpenSSL's `cipher_aes_gcm_hw.c`, under the contract `provUpdateSpecNoWrap (provRepOf Rep)`, `internalOk` (bundle `AesGcmDebian_InputNoWrap`: `provUpdateSpec` of bundle `AesGcmDebian_Spec` with one more precondition): the function is a symbol of the code block, and for every placement `pl` of `opensslDebianAesGcmLib` and every hook table with `EnvOk`, at its address, for every frame and every entry state satisfying the precondition, execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's data objects lent and handed back unchanged. `provRepOf Rep` says the engine bytes of `PROV_AES_GCM_CTX` (offset 248, 712 bytes) hold a `GCM128_CONTEXT` represented by `Rep` with the `AES_KEY` at `ctx + 704`, which holds the key schedule of the state's key, and a `ctr` pointer (offset 696) to `aes_v8_ctr32_encrypt_blocks` or its `_unroll12_eor3` form. Ghost $(pm, key, iv, A, ct, io, x, o, cap)$, $C$ = $ct$ or the empty string.
--   - **Before:** the 88 parameter bytes $pm$ owned at `ctx`; the engine representing $\langle key, iv, A, ct \rangle$; `len` bytes $x$ at `in`, with `NoSignedWrap in len` (the address `in` read as a signed 64-bit integer, plus `len`, is at most $2^{63}$), and $o$ at `out` (in place or separate), $|C| + len \le 2^{36} - 32$; the capability word with `CapOk cap`; a 368-byte stack frame.
--   - **After:** `w0` $= 1$; `ctrBytes key iv |C| x` at `out`; $pm$ unchanged; the engine representing $\langle key, iv, A, C \mathbin{+\!\!+} c \rangle$, with $c$ the output when the `enc` bit of $pm$ is set and $x$ otherwise.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), providers/implementations/ciphers/cipher_aes_gcm_hw.c lines 61–124 (generic_aes_gcm_cipher_update)

import Definitions.hex_da.hex_f0.Def_AesGcmDebian_InputNoWrap

namespace AesGcmDebian

theorem internalOk_generic_aes_gcm_cipher_update_of_gcmOk_v2 (Rep : GcmRep) (h : GcmOk Rep) :
    internalOk "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]"
      (provUpdateSpecNoWrap (provRepOf Rep)) := by
  sorry

end AesGcmDebian
