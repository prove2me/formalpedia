-- Prove2me | Theorems.hex_e4.hex_49.Thm_AesGcmDebianAll_Bs_layerA_pf_bs
-- name    : AesGcmDebianAll.Bs.layerA_pf_bs
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:15:44.318714+00:00
-- url     : https://prove2.me/theorems/e449f713-2c33-5d1e-9697-400e0d4c94e1
-- title:
--   AesGcmDebianAll.Bs.layerA_pf_bs (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks`, carved for this platform from the Lean development *Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16)))* by the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmDebianAll.Bs`, with `open AesGcmDebian AesGcmDebian.Fips197`):
--
--   ```lean
--   theorem layerA_pf_bs (V : VF) (b : Nat → List (BitVec 8)) (k0 : List (BitVec 8))
--       (hb : ∀ r, r < 8 → (b r).length = 16) (hk : k0.length = 16)
--       (hV : ∀ r, r < 8 → V r = rv32 (vOfBytes (b r))) (h8 : V 8 = rv32 (vOfBytes k0))
--       (h9 : V 9 = cM0SR) (env : Nat → BitVec 128) :
--       Rep qmap stdRegs (runOps env segA V) (fun r => shiftRows (xorBytes (b r) k0))
--   ```
--
--   **Definitions.** The statement is written with `AesGcmDebianAll.Bs.Rep`, `AesGcmDebianAll.Bs.VF`, `AesGcmDebianAll.Bs.cM0SR`, `AesGcmDebianAll.Bs.qmap`, `AesGcmDebianAll.Bs.runOps`, `AesGcmDebianAll.Bs.rv32`, `AesGcmDebianAll.Bs.segA` and `AesGcmDebianAll.Bs.vOfBytes` (definitions bundle `BsD000` of this split); `AesGcmDebianAll.Bs.stdRegs` (definitions bundle `BsD001` of this split).
--
--   **Used by.** The proof of `AesGcmDebianAll.Bs.e8run_correct_bs` of this split imports it.
-- source:
--   the submitter, written with Claude (bit-sliced circuit = FIPS 197 AES, machine walks of _bsaes_encrypt8_alt, _bsaes_key_convert and the CTR driver), Machine-code proof of ossl_bsaes_ctr32_encrypt_blocks (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library, bit-sliced NEON AES-CTR) against its GCTR contract on semantics v2 (onCpu BaseCpu (bsCtrSpec (128 Nr - 16))); after the milestone AesGcmDebianAll.publicOk_ossl_bsaes_ctr32_encrypt_blocks of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_78.hex_c0.Def_BsD000
import Definitions.hex_3f.hex_94.Def_BsD001

section

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

theorem layerA_pf_bs (V : VF) (b : Nat → List (BitVec 8)) (k0 : List (BitVec 8))
    (hb : ∀ r, r < 8 → (b r).length = 16) (hk : k0.length = 16)
    (hV : ∀ r, r < 8 → V r = rv32 (vOfBytes (b r))) (h8 : V 8 = rv32 (vOfBytes k0))
    (h9 : V 9 = cM0SR) (env : Nat → BitVec 128) :
    Rep qmap stdRegs (runOps env segA V) (fun r => shiftRows (xorBytes (b r) k0)) := by
  sorry

end AesGcmDebianAll.Bs
end
