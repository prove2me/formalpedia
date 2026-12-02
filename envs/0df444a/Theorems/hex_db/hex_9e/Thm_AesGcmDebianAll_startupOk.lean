-- Prove2me | Theorems.hex_db.hex_9e.Thm_AesGcmDebianAll_startupOk
-- name    : AesGcmDebianAll.startupOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:04:33.182366+00:00
-- url     : https://prove2.me/theorems/db9e9e00-ec03-51ad-a465-3b82e82480b7
-- title:
--   armcap.c, OPENSSL_cpuid_setup — from the load image sets OpenSSL's capability word from the auxiliary vector and MIDR_EL1, or from OPENSSL_armcap; called again it changes nothing
-- statement:
--   `StartupOk` (bundle `AesGcmDebianAll_Spec`): `OPENSSL_cpuid_setup` is an export of `opensslDebianAesGcmAllLib`, and on the semantics with CPU features (`Arm64.V2.isa`), for every CPU `cpu`, every answer function `aux` of `getauxval` that reports `cpu` (`aux 16 = some cpu.hwcap`, `aux 26 = some cpu.hwcap2`), every environment `env` a process can have (`Glibc.EnvironOk env`), every locale white space `isSpace`, every address `ea` of the calling thread's `errno`, every placement and every hook table with `EnvOk` whose `getauxval`, `getenv` and `strtoul` meet glibc's contracts `Glibc.getauxvalSpec aux ea`, `Glibc.getenvSpec env` and `Glibc.strtoulSpec isSpace ea` (`StartupHooks`; bundles `Glibc_Getauxval`, `Glibc_Getenv`, `Glibc_Strtoul`), at the function's address, two contracts hold, each with every byte the precondition owns or reads below $2^{48}$ and the read-only data objects lent: for every frame and entry state satisfying the precondition, execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding.
--   - `setupSpec env isSpace ea cpu` (from the load image), ghost $e$. **Before:** the four 32-bit data objects of `armcap.c` (`trigger`, `OPENSSL_armv8_rsa_neonized`, `OPENSSL_arm_midr`, `OPENSSL_armcap_P`) zero and owned; the value string of `OPENSSL_armcap` in `env` (`Glibc.envLookup`), read-only, when the variable is set; `errno` $= e$ at `ea`, owned; a frame of $32 + 4096$ bytes. **After:** `trigger` $= 1$; if `OPENSSL_armcap` is set to the string $s$, `OPENSSL_armcap_P` holds the low 32 bits of the value glibc's `strtoul` returns for $s$ with base 0 (`Glibc.strtoulRun isSpace s 0`), the other two words stay 0, and `errno` is what that call leaves (`ERANGE` when the value exceeds $2^{64} - 1$, else $e$); otherwise `OPENSSL_armcap_P = capOf cpu`, `OPENSSL_arm_midr = midrOf cpu` and `OPENSSL_armv8_rsa_neonized = rsaOf cpu` (bundle `AesGcmDebianAll_Cpu`, the transcription of the code's computation), and `errno` stays $e$ (`getauxval` sets nothing for the two types it is asked); the value string handed back.
--   - `setupAgainSpec`. **Before:** the four words $t, r, m, c$ owned, $t \ne 0$. No stack. **After:** the four words unchanged.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/armcap.c lines 254–445 (OPENSSL_cpuid_setup)

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem startupOk :
    StartupOk := by
  sorry

end AesGcmDebianAll
