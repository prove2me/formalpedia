-- Prove2me | Theorems.hex_f7.hex_7c.Thm_AesGcmDebianAll_tablesOk
-- name    : AesGcmDebianAll.tablesOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T01:41:21.471187+00:00
-- url     : https://prove2.me/theorems/f77cff21-010d-576b-b4b5-579d362c6aa5
-- title:
--   The data object .data.rel.ro of cipher_aes_gcm_hw.o holds the two AES-GCM provider tables
-- statement:
--   `TablesOk`: for every placement `pl`, the library's data object `libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro`, after the loader's relocations for `pl` (`patchedData pl`), is exactly the 96 bytes of the addresses of `tableFns` as little-endian 64-bit words: the table `armv8_aes_gcm` (`armv8_aes_gcm_initkey`, `ossl_gcm_setiv`, `ossl_gcm_aad_update`, `generic_aes_gcm_cipher_update`, `ossl_gcm_cipher_final`, `ossl_gcm_one_shot`) followed by the table `aes_gcm` (the same with `aes_gcm_initkey` first), each address that of the function under `pl` (bundle `AesGcmDebianAll_Spec`). This is the conjunct of the goal `AesGcmDebianAll.allCpuOk` that says a caller reaching a function through a table reaches the one whose contract is stated.
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, the data object .data.rel.ro (the provider tables armv8_aes_gcm and aes_gcm) of libdefault-lib-cipher_aes_gcm_hw.o

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem tablesOk :
    TablesOk := by
  sorry

end AesGcmDebianAll
