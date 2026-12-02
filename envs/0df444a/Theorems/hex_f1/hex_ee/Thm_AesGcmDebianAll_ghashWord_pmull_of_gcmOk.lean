-- Prove2me | Theorems.hex_f1.hex_ee.Thm_AesGcmDebianAll_ghashWord_pmull_of_gcmOk
-- name    : AesGcmDebianAll.ghashWord_pmull_of_gcmOk
-- status  : Disproved
-- author  : @dbenbenn
-- created : 2026-12-02T03:55:15.241318+00:00
-- url     : https://prove2.me/theorems/f1ee20e0-6c83-5c55-940d-73cda1ac8a96
-- title:
--   A GCM128 context holding the PMULL GHASH function was keyed for the PMULL configuration, given the every-CPU gcm128 contracts
-- statement:
--   For every representation $Rep$ of `GCM128_CONTEXT` with `AesGcmDebianAll.GcmOk Rep` (the every-CPU contracts of the `gcm128.c` functions in Debian's OpenSSL 3.5.9 AArch64 object code, bundle `AesGcmDebianAll_Spec`): for every configuration $cfg$ (AES implementation and GHASH implementation, `GcmCfg`), placement $pl$ for which some hook table meets `EnvOk`, context address $ctx$, key-schedule address $ks$, 448 bytes $cb$, key $key$, IV $iv$, AAD $A$, ciphertext state $ct$ and key-schedule bytes $kb$ with `KeyOk cfg.impl key kb`: if $Rep$ represents the state $\langle key, some\ iv, A, ct\rangle$ by the bytes $cb$ for $cfg$, $|ct| + 64 \le 2^{36} - 32$ (counting $ct$ as the empty string when `none`), and the 8 little-endian bytes of $cb$ at offset 360 (the `ghash` function pointer of `funcs`) are the address of `gcm_ghash_v8` under $pl$, then $cfg$ has `pmull = true`.
--
--   The reason it holds: with `pmull = false` the contracts of `CRYPTO_gcm128_encrypt` must hold on a CPU that reports FP, Advanced SIMD (and AES for the ARMv8 AES code) but not PMULL, and encrypting 64 bytes calls the function stored at offset 360, here `gcm_ghash_v8`, whose first PMULL instruction then raises SIGILL on that CPU.
--   $$\forall\, Rep,\ \mathrm{GcmOk}(Rep) \to \forall\, cfg\ pl\ ctx\ ks\ cb\ key\ iv\ A\ ct\ kb,\ (\exists X,\ \mathrm{EnvOk}(pl, X)) \to Rep(cfg, pl, ctx, ks, cb, \langle key, iv, A, ct\rangle) \to |cb| = 448 \to \mathrm{KeyOk}(cfg.impl, key, kb) \to |ct| + 64 \le 2^{36} - 32 \to \mathrm{le64}(cb, 360) = \mathrm{addr}_{pl}(\texttt{gcm\_ghash\_v8}) \to cfg.pmull = \mathrm{true}$$
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, crypto/modes/gcm128.c, CRYPTO_gcm128_init (gcm_get_funcs: the PMULL GHASH functions gcm_*_v8 are installed exactly when ARMV8_PMULL is set) and CRYPTO_gcm128_encrypt, consequence of the every-CPU gcm128 contracts GcmOk (bundle AesGcmDebianAll_Spec)

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem ghashWord_pmull_of_gcmOk (Rep : GcmRep) (h : GcmOk Rep) :
    ∀ (cfg : GcmCfg) (pl : Arm64.Obj.Placement) (ctx ks : BitVec 64) (cb : List (BitVec 8))
      (key iv A : List (BitVec 8)) (ct : Option (List (BitVec 8))) (kb : List (BitVec 8)),
      (∃ ex, EnvOk pl ex) →
      Rep cfg pl ctx ks cb ⟨key, some iv, A, ct⟩ → cb.length = 448 → KeyOk cfg.impl key kb →
      (ct.getD []).length + 64 ≤ 2 ^ 36 - 32 →
      AesGcmDebian.uAt 8 cb 360 = (opensslDebianAesGcmAllLib.fnAddr pl "gcm_ghash_v8").toNat →
      cfg.pmull = true := by
  sorry

end AesGcmDebianAll
