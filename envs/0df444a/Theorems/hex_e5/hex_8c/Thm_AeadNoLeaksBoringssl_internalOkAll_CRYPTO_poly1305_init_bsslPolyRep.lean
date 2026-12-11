-- Prove2me | Theorems.hex_e5.hex_8c.Thm_AeadNoLeaksBoringssl_internalOkAll_CRYPTO_poly1305_init_bsslPolyRep
-- name    : AeadNoLeaksBoringssl.internalOkAll_CRYPTO_poly1305_init_bsslPolyRep
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T01:19:17.026677+00:00
-- url     : https://prove2.me/theorems/e58c387e-06f8-52ef-8aa8-7250068f37a5
-- title:
--   poly1305.cc, CRYPTO_poly1305_init — establishes bsslPolyRep, trace unchanged
-- statement:
--   `CRYPTO_poly1305_init(state, key)` of BoringSSL's `crypto/poly1305/poly1305.cc`, in our AArch64 build, meets `polyInitSpec 0 bsslPolyRep` on every CPU and for every environment with `EnvOk`, with no bound on addresses: from a 512-byte state buffer and a 32-byte key, owned or read-only, the call leaves the buffer representing that key with no bytes absorbed, in the representation `bsslPolyRep` (bundle `ChachaPolyBoringssl_PolyRepV2`), and keeps the execution trace unchanged (`keepsTrace`).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/poly1305/poly1305.cc: CRYPTO_poly1305_init

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Definitions.hex_88.hex_d4.Def_ChachaPolyBoringssl_PolyRepV2

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (polyInitSpec bsslPolyRep)

theorem AeadNoLeaksBoringssl.internalOkAll_CRYPTO_poly1305_init_bsslPolyRep :
    internalOkAll "CRYPTO_poly1305_init" (fun _ _ => (polyInitSpec 0 bsslPolyRep).keepsTrace) := by
  sorry
