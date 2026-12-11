-- Prove2me | Theorems.hex_e6.hex_f0.Thm_AeadNoLeaksBoringssl_internalOkAll_poly1305_blocks
-- name    : AeadNoLeaksBoringssl.internalOkAll_poly1305_blocks
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T01:19:14.892991+00:00
-- url     : https://prove2.me/theorems/e6f09125-722d-59c4-b05a-ca2c02d637f7
-- title:
--   poly1305.cc, poly1305_update (the block routine) — trace unchanged
-- statement:
--   The internal block routine `poly1305_update(state, in, len)` of BoringSSL's `crypto/poly1305/poly1305.cc`, in our AArch64 build, meets `polyBlocksSpec` (bundle `ChachaPolyBoringssl_PolyRepV2`) on every CPU and for every environment with `EnvOk`, with no bound on addresses: given a state with valid limbs and a message, owned or read-only, the routine keeps the key part of the state, leaves an accumulator congruent modulo $2^{130}-5$ to RFC 8439's loop run on the message, and uses 4144 bytes of stack. In addition the execution trace on return is the trace on entry (`keepsTrace`), so the routine makes no allocation.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/poly1305/poly1305.cc: poly1305_update, the static block routine

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Definitions.hex_88.hex_d4.Def_ChachaPolyBoringssl_PolyRepV2

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (polyBlocksSpec)

theorem AeadNoLeaksBoringssl.internalOkAll_poly1305_blocks :
    internalOkAll "_ZN12_GLOBAL__N_115poly1305_updateEPNS_17poly1305_state_stEPKhm [crypto_poly1305_poly1305_cc]"
      (fun _ _ => polyBlocksSpec.keepsTrace) := by
  sorry
