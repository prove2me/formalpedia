-- Prove2me | Theorems.hex_ec.hex_73.Thm_AesGcmPlain_E192_loop_rest_pg
-- name    : AesGcmPlain.E192.loop_rest_pg
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:47:27.237767+00:00
-- url     : https://prove2.me/theorems/ec7369e6-0f9f-52b8-baa7-03195a8f429e
-- title:
--   AesGcmPlain.E192.loop_rest_pg (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain.E192`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain`, `open E192L1Seg E192L2Seg in`):
--
--   ```lean
--   theorem loop_rest_pg (s : State) (pc : BitVec 64) (h l : BitVec 64) (j : Nat)
--       (h11 : s.regs.regs 11#5 = zw h) (h10 : s.regs.regs 10#5 = l)
--       (h12 : s.regs.regs 12#5 = cnt h (j + 3)) :
--       let s' := runI iE192L2 (shlS (runI iE192L1 s) pc)
--       s'.vregs.regs 0#5 = ctrW (h ++ l) (j + 4) ∧ s'.vregs.regs 1#5 = ctrW (h ++ l) (j + 5) ∧
--       s'.vregs.regs 2#5 = ctrW (h ++ l) (j + 6) ∧
--       s'.regs.regs 12#5 = cnt h (j + 7) ∧
--       s'.regs.regs 9#5 = zw h ||| (revW (cnt h (j + 7)) <<< 32) ∧
--       s'.regs.regs 0#5 = s.regs.regs 0#5 + 64#64 ∧
--       s'.regs.regs 2#5 = s.regs.regs 2#5 + 64#64 ∧
--       s'.pstate = (AddWithCarry64 (s.regs.regs 0#5 + 64#64) (~~~(s.regs.regs 5#5)) true).2 ∧
--       s'.mem = writeBlocks s.mem (s.regs.regs 2#5) (fun i => s'.vregs.regs (BitVec.ofNat 5 (4 + i))) 4 ∧
--       s'.sp = s.sp ∧
--       (∀ r, r ∉ scr → s'.regs.regs r = s.regs.regs r) ∧
--       (∀ r : BitVec 5, 12 ≤ r.toNat → r.toNat < 30 → s'.vregs.regs r = s.vregs.regs r)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmPlain.cnt`, `AesGcmPlain.ctrW`, `AesGcmPlain.iE192L1`, `AesGcmPlain.iE192L2`, `AesGcmPlain.revW`, `AesGcmPlain.runI`, `AesGcmPlain.shlS`, `AesGcmPlain.writeBlocks`, `AesGcmPlain.zw` and `AesGcmPlain.E192.scr` (definitions bundle `PlnG000` of this split).
--
--   **Used by.** The proof of `AesGcmPlain.E192.loop_run_pg` of this split imports it.
-- source:
--   the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof), Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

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
import Definitions.hex_16.hex_24.Def_PlnG000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

open E192L1Seg E192L2Seg in
theorem loop_rest_pg (s : State) (pc : BitVec 64) (h l : BitVec 64) (j : Nat)
    (h11 : s.regs.regs 11#5 = zw h) (h10 : s.regs.regs 10#5 = l)
    (h12 : s.regs.regs 12#5 = cnt h (j + 3)) :
    let s' := runI iE192L2 (shlS (runI iE192L1 s) pc)
    s'.vregs.regs 0#5 = ctrW (h ++ l) (j + 4) ∧ s'.vregs.regs 1#5 = ctrW (h ++ l) (j + 5) ∧
    s'.vregs.regs 2#5 = ctrW (h ++ l) (j + 6) ∧
    s'.regs.regs 12#5 = cnt h (j + 7) ∧
    s'.regs.regs 9#5 = zw h ||| (revW (cnt h (j + 7)) <<< 32) ∧
    s'.regs.regs 0#5 = s.regs.regs 0#5 + 64#64 ∧
    s'.regs.regs 2#5 = s.regs.regs 2#5 + 64#64 ∧
    s'.pstate = (AddWithCarry64 (s.regs.regs 0#5 + 64#64) (~~~(s.regs.regs 5#5)) true).2 ∧
    s'.mem = writeBlocks s.mem (s.regs.regs 2#5) (fun i => s'.vregs.regs (BitVec.ofNat 5 (4 + i))) 4 ∧
    s'.sp = s.sp ∧
    (∀ r, r ∉ scr → s'.regs.regs r = s.regs.regs r) ∧
    (∀ r : BitVec 5, 12 ≤ r.toNat → r.toNat < 30 → s'.vregs.regs r = s.vregs.regs r) := by
  sorry

end AesGcmPlain.E192
end
