-- Prove2me | Theorems.hex_fe.hex_15.Thm_AeadNoLeaksBoringssl_publicOkAll_ERR_get_error_clear_error_initOk
-- name    : AeadNoLeaksBoringssl.publicOkAll_ERR_get_error_clear_error_initOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-08T22:57:30.188278+00:00
-- url     : https://prove2.me/theorems/fe154d3c-bf4a-5ea4-8d3c-b5452e62aae3
-- title:
--   err.h, ERR_get_error and ERR_clear_error — allocate only the thread's error state; the load image holds no block
-- statement:
--   Three conjuncts (bundle [`AeadNoLeaksBoringssl_Spec`](https://prove2.me/theorems/46115906-24b3-58aa-9aee-f3e952d429b2)):
--   - `publicOkAll "ERR_get_error" (errQueueSpec …)` and `publicOkAll "ERR_clear_error" (errQueueSpec …)` (frames 4,240 and 4,224 bytes): each is an export and meets the contract of `ERR_put_error` (`putErrorSpec`): from `libState repC env o`, it returns with the library's blocks grown at most by the thread-local array and the error state, with an error state when the threads interface is reliable and there is room for creating it, and the trace grown by allocator events that, replayed from `o`'s blocks, leave exactly the blocks after; or the process ends for lack of memory, only when there is no room. Both look the error state up and create it on a thread that has none, so even `ERR_get_error` on a fresh thread allocates 440 bytes, kept until the thread exits.
--   - `InitOk repC`: for every environment, the load image of the library's writable data objects (all zero) together with the C library's capacity for one more thread-specific data key entails `repC env .none`: a program starts with the library holding no block.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/err.h and crypto/err/err.cc (ERR_get_error, ERR_clear_error, err_get_state)

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.publicOkAll_ERR_get_error_clear_error_initOk :
    publicOkAll "ERR_get_error" (errQueueSpec (fr "ERR_get_error") repC) ∧
      publicOkAll "ERR_clear_error" (errQueueSpec (fr "ERR_clear_error") repC) ∧ InitOk repC := by
  sorry
