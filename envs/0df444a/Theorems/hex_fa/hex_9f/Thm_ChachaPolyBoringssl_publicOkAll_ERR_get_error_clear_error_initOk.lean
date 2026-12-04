-- Prove2me | Theorems.hex_fa.hex_9f.Thm_ChachaPolyBoringssl_publicOkAll_ERR_get_error_clear_error_initOk
-- name    : ChachaPolyBoringssl.publicOkAll_ERR_get_error_clear_error_initOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T02:30:34.574084+00:00
-- url     : https://prove2.me/theorems/fa9f7d6f-20ef-515d-a63e-227e34bb50b5
-- title:
--   err.h, ERR_get_error and ERR_clear_error — remove the least recent error, or clear the queue
-- statement:
--   Three conjuncts about the library-state representation `repC` (bundle `ChachaPolyBoringssl_AeadSpec`), whose error state $s$ (`ErrQ`) is `none` while the calling thread has none and `some q` once it exists, holding the queue $q$, oldest first:
--   - `InitOk repC`: for every environment, the load image of the library's writable data objects (`bssInit`, all zero) entails `repC env none`, the library state with no error state.
--   - `ERR_get_error()` under `publicOkAll` with `getErrorSpec` and a stack frame of 4,240 bytes, ghost $s$: **Before:** `libState repC env s` (the library state with error state $s$, the allocator's pool and `errno`). **After:** `w0` $=$ the head of the queue (the oldest error), or $0$ when the queue is empty or $s$ is `none`; `libStateAfter repC env (Looked env.reliable (s.map List.tail))`, the oldest error removed: for `some q`, the state `some q.tail`; for `none`, a new empty state `some []`, or, only when the C library is not reliable (`env.reliable` false), still `none`.
--   - `ERR_clear_error()` under `publicOkAll` with `clearErrorSpec` and a stack frame of 4,224 bytes, ghost $s$: **Before:** `libState repC env s`. **After:** `libStateAfter repC env (Looked env.reliable (s.map fun _ => []))`, the queue emptied: for `some q`, `some []`; for `none`, `some []`, or, only when the C library is not reliable, still `none`.
--
--   `publicOkAll`: the function is an export of the library and, for every CPU, environment and hooks with `EnvOk`, from every entry state meeting the precondition, at any address, it returns with the postcondition, the stack pointer and callee-saved registers restored and the frame untouched, or, only when the thread has no error state yet ($s$ = `none`, the call allocating one), the process ends for lack of memory.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/err.h and crypto/err/err.cc (ERR_get_error, ERR_clear_error)

import Definitions.hex_f1.hex_5d.Def_ChachaPolyBoringssl_AeadSpec

open ChachaPolyBoringssl

theorem ChachaPolyBoringssl.publicOkAll_ERR_get_error_clear_error_initOk :
    InitOk repC ∧
      publicOkAll "ERR_get_error" (getErrorSpec (fr "ERR_get_error") repC) ∧
      publicOkAll "ERR_clear_error" (clearErrorSpec (fr "ERR_clear_error") repC) := by
  sorry
