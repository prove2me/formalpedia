-- Prove2me | Theorems.hex_ff.hex_ec.Thm_AesGcmPlain_E128_e128_core_pf
-- name    : AesGcmPlain.E128.e128_core_pf
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:09:23.458947+00:00
-- url     : https://prove2.me/theorems/ffec1486-791c-5094-8098-0468802f767d
-- title:
--   AesGcmPlain.E128.e128_core_pf (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 kernel aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against its AES-GCM bulk contract on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 16 true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor; stepping library adapted from the mission's AesGcmDebianAllFw). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain.E128`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain`):
--
--   ```lean
--   theorem e128_core_pf {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
--       (hP : opensslDebianAesGcmAllLib.Placeable pl) {g : LG} {t : State}
--       (L : Layout g t.mem) (hkl : g.key.length = 16) (hN : 1 ≤ g.N)
--       (houtR : Rd t.mem g.out (16 * g.N))
--       (hpc : t.pc = pl.base + BitVec.ofNat 64 (15584 + 44)) (hrun : t.status = .Running)
--       (hCL : (P pl ex).CodeLoaded t.mem) (hal : t.spAligned = true) (hsp : t.sp = g.sp0)
--       (h0 : t.regs.regs 0#5 = g.inp) (h1 : t.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N))
--       (h2 : t.regs.regs 2#5 = g.out) (h3 : t.regs.regs 3#5 = g.xiP)
--       (h8 : t.regs.regs 8#5 = g.keyP) (h16 : t.regs.regs 16#5 = g.ivP)
--       (hcpu : CpuHas kbits cpu := by assumption) :
--       Reach cpu (P pl ex) t (AtEnd pl ex g t.mem 18052 true t.regs.regs)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.CpuHas`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach`, `AesGcmPlain.AtEnd`, `AesGcmPlain.LG`, `AesGcmPlain.Layout`, `AesGcmPlain.Rd` and `AesGcmPlain.kbits` (definitions bundle `PlnF000` of this split).
--
--   **Used by.** The proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor; stepping library adapted from the mission's AesGcmDebianAllFw), Machine-code proof of the AArch64 kernel aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against its AES-GCM bulk contract on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 16 true)); after the milestone AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_1f.hex_f5.Def_PlnF000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E128

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

theorem e128_core_pf {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {g : LG} {t : State}
    (L : Layout g t.mem) (hkl : g.key.length = 16) (hN : 1 ≤ g.N)
    (houtR : Rd t.mem g.out (16 * g.N))
    (hpc : t.pc = pl.base + BitVec.ofNat 64 (15584 + 44)) (hrun : t.status = .Running)
    (hCL : (P pl ex).CodeLoaded t.mem) (hal : t.spAligned = true) (hsp : t.sp = g.sp0)
    (h0 : t.regs.regs 0#5 = g.inp) (h1 : t.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N))
    (h2 : t.regs.regs 2#5 = g.out) (h3 : t.regs.regs 3#5 = g.xiP)
    (h8 : t.regs.regs 8#5 = g.keyP) (h16 : t.regs.regs 16#5 = g.ivP)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) t (AtEnd pl ex g t.mem 18052 true t.regs.regs) := by
  sorry

end AesGcmPlain.E128
end
