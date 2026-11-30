-- Prove2me | Theorems.hex_f7.hex_68.Thm_AesGcmDebian_publicOk_ossl_gcm_cipher_final_of_gcm128_finish_tag
-- name    : AesGcmDebian.publicOk_ossl_gcm_cipher_final_of_gcm128_finish_tag
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T22:36:20.634641+00:00
-- url     : https://prove2.me/theorems/f768c243-73ac-525b-a677-d68a7871b8ae
-- title:
--   If CRYPTO_gcm128_finish and CRYPTO_gcm128_tag meet their contracts, so does ossl_gcm_cipher_final
-- statement:
--   For every representation `Rep`: if `CRYPTO_gcm128_finish` meets `gcmFinishSpec Rep` and `CRYPTO_gcm128_tag` meets `gcmTagSpec Rep`, then `ossl_gcm_cipher_final(ctx, tag)` meets `provFinalSpec (provRepOf Rep)`: from an engine representing key, IV, AAD and ciphertext, with a nonzero `tag` and a 4256-byte stack frame, when encrypting it returns $1$, writes the first 16 bytes of the tag block of the represented message at `tag` and sets the tag length to 16; when decrypting it returns $1$ exactly when the `taglen` bytes at `tag` are the leading bytes of that tag block, and $0$ otherwise; in both cases the engine then represents the keyed state. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmLib`, and for every placement and hook table with `EnvOk`, the placed function meets the contract (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's data objects lent to the call; `internalOk` is the same for a local (non-exported) symbol (bundle `AesGcmDebian_Spec`). `provRepOf Rep` represents the provider's engine bytes by the `GCM128_CONTEXT` representation `Rep` at offset 248, the AES key schedule of the key at offset 704 and a counter-mode routine pointer at offset 696. This is a step of the goal `AesGcmDebian.publicOk_ossl_prov_aes_hw_gcm_and_exists_provOk_v2`.
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function ossl_gcm_cipher_final of the compiled object libcommon-lib-ciphercommon_gcm_hw.o

import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

namespace AesGcmDebian

theorem publicOk_ossl_gcm_cipher_final_of_gcm128_finish_tag (Rep : GcmRep)
    (hfin : publicOk "CRYPTO_gcm128_finish" (gcmFinishSpec Rep))
    (htag : publicOk "CRYPTO_gcm128_tag" (gcmTagSpec Rep)) :
    publicOk "ossl_gcm_cipher_final" (provFinalSpec (provRepOf Rep)) := by
  sorry

end AesGcmDebian
