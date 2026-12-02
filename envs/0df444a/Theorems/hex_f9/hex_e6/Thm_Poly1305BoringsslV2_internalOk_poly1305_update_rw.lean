-- Prove2me | Theorems.hex_f9.hex_e6.Thm_Poly1305BoringsslV2_internalOk_poly1305_update_rw
-- name    : Poly1305BoringsslV2.internalOk_poly1305_update_rw
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T09:36:24.742603+00:00
-- url     : https://prove2.me/theorems/f9e6c095-5207-5a47-85c0-5919753d6a3f
-- title:
--   BoringSSL Poly1305 (18d1ab4f) on AArch64 — the block routine poly1305_update meets its contract with an owned message
-- statement:
--   Total correctness of the internal function `poly1305_update` (C++ symbol `_ZN12_GLOBAL__N_115poly1305_updateEPNS_17poly1305_state_stEPKhm`) of the AArch64 object code of BoringSSL's `poly1305.cc` at commit `18d1ab4f` (`Poly1305BoringsslV2.boringsslPoly1305Lib`), under the contract `Poly1305BoringsslV2.blocksSpecRw`, for every placement of the library under which it is `Placeable`. The function is a symbol of the code block, though not exported (`Poly1305BoringsslV2.internalOk`). For every ghost value $(st, m)$, every frame $R$ and every entry state at the function with the stack pointer 16-byte aligned whose memory satisfies the precondition separately from $R$, execution terminates and returns to the caller with the stack pointer and the callee-saved registers restored, $R$ untouched and the postcondition holding; it never panics, exits or runs out of memory.
--   - **Before:** `x0` points to the 56 owned bytes $st$ of the state's limbs with `StateOk` $st$; `x1` points to the owned bytes $m$; `x2` $= |m|$ (any length); the caller lends the 16 bytes below the stack pointer.
--   - **After:** `x0` points to 56 bytes $st'$ with `StateOk` $st'$ and the same first 36 bytes, whose accumulator satisfies `limbVal (hLimb st')` $\equiv$ `accumulate (limbVal (rLimb st)) (limbVal (hLimb st)) m` $\pmod{2^{130} - 5}$; the bytes $m$, still owned and unchanged, and the stack frame are handed back.
--
--   This is the milestone `Poly1305BoringsslV2.internalOk_poly1305_update` with the message owned rather than read-only. The exported `CRYPTO_poly1305_update` and `CRYPTO_poly1305_finish` call the routine on the state's own `buf` (poly1305.cc, lines 227 and 260), memory they own read-write and must return read-write; a read-only points-to only records that a byte is readable, so the milestone's contract cannot hand that ownership back to them.
-- source:
--   BoringSSL commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/poly1305/poly1305.cc lines 53-148 (poly1305_update), compiled for AArch64: contract with the message owned read-write

import Definitions.hex_2c.hex_65.Def_Poly1305BoringsslV2_Rep

namespace Poly1305BoringsslV2

theorem internalOk_poly1305_update_rw :
    internalOk
      "_ZN12_GLOBAL__N_115poly1305_updateEPNS_17poly1305_state_stEPKhm [boringssl_poly1305]"
      (fun _ => blocksSpecRw) := by
  sorry

end Poly1305BoringsslV2
