-- Prove2me | Theorems.hex_e7.hex_33.Thm_AesGcmAllKenc256_epi_done_e256
-- name    : AesGcmAllKenc256.epi_done_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T02:54:02.881711+00:00
-- url     : https://prove2.me/theorems/e7334409-5614-5d21-ba8c-77eee71ad38a
-- title:
--   AesGcmAllKenc256.epi_done_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true* by the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library). The statement and its proof are that development's. It formalizes the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmAllKenc256`, with `open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll`):
--
--   ```lean
--   theorem epi_done_e256 {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (s0 s t u : State)
--       (hss : s.sp = s0.sp) (hsr : s.regs.regs = s0.regs.regs) (hsv : s.vregs.regs = s0.vregs.regs)
--       (A : AtPro pl ex s t) {g : LG} {ivP : BitVec 64}
--       (AE : AtEnd pl ex g t.mem ivP t.regs.regs u) (hsp0 : g.sp0 = s0.sp - 80#64)
--       (frO : ∀ i j, i < 80 → j < 16 * g.N →
--         s0.sp - 80#64 + BitVec.ofNat 64 i ≠ g.out + BitVec.ofNat 64 j)
--       (frX : ∀ i j, i < 80 → j < 16 → s0.sp - 80#64 + BitVec.ofNat 64 i ≠ g.xiP + BitVec.ofNat 64 j)
--       (frI : ∀ i j, i < 80 → j < 16 → s0.sp - 80#64 + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
--       (hRd : Rd u.mem u.sp 80) (Q : State → Prop)
--       (hQ : ∀ s' : State, s'.status = .Running → s'.pc = s0.regs.regs 30#5 → s'.sp = s0.sp →
--         (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → s'.regs.regs k = s0.regs.regs k) →
--         (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
--           (s'.vregs.regs k).truncate 64 = (s0.vregs.regs k).truncate 64) →
--         s'.mem = u.mem → s'.regs.regs 0#5 = BitVec.ofNat 64 (16 * g.N) → Q s')  (hcpu : CpuHas kbits cpu := by assumption) :
--       Reach cpu (P pl ex) u Q
--   ```
--
--   **Definitions.** The statement is written with `AesGcmAllFw.CpuHas`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach`, `AesGcmAllKenc256.AtEnd`, `AesGcmAllKenc256.AtPro`, `AesGcmAllKenc256.LG` and `AesGcmAllKenc256.Rd` (definitions bundle `Kd256B000` of this split); `AesGcmAllKenc256.kbits` (definitions bundle `Kd256B001` of this split).
--
--   **Used by.** The proof of `AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel` of this split imports it.
-- source:
--   the submitter, written with Claude (batch q610 of the mission; the walk is mission B's proof of the same kernel on semantics v1, ported to the v2 stepping library), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a, 11-object library) on semantics v2 against its AES-GCM bulk contract kernelSpecF 80 32 true; after the milestone AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_06.hex_8b.Def_Kd256B000
import Definitions.hex_9d.hex_45.Def_Kd256B001

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

section
variable {pl : Placement} {ex : String → Option (State → State)}

theorem epi_done_e256 {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (s0 s t u : State)
    (hss : s.sp = s0.sp) (hsr : s.regs.regs = s0.regs.regs) (hsv : s.vregs.regs = s0.vregs.regs)
    (A : AtPro pl ex s t) {g : LG} {ivP : BitVec 64}
    (AE : AtEnd pl ex g t.mem ivP t.regs.regs u) (hsp0 : g.sp0 = s0.sp - 80#64)
    (frO : ∀ i j, i < 80 → j < 16 * g.N →
      s0.sp - 80#64 + BitVec.ofNat 64 i ≠ g.out + BitVec.ofNat 64 j)
    (frX : ∀ i j, i < 80 → j < 16 → s0.sp - 80#64 + BitVec.ofNat 64 i ≠ g.xiP + BitVec.ofNat 64 j)
    (frI : ∀ i j, i < 80 → j < 16 → s0.sp - 80#64 + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (hRd : Rd u.mem u.sp 80) (Q : State → Prop)
    (hQ : ∀ s' : State, s'.status = .Running → s'.pc = s0.regs.regs 30#5 → s'.sp = s0.sp →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → s'.regs.regs k = s0.regs.regs k) →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
        (s'.vregs.regs k).truncate 64 = (s0.vregs.regs k).truncate 64) →
      s'.mem = u.mem → s'.regs.regs 0#5 = BitVec.ofNat 64 (16 * g.N) → Q s')  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) u Q := by
  sorry

end

end AesGcmAllKenc256
end
