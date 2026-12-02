-- Prove2me | Theorems.hex_fd.hex_2b.Thm_AesGcmPlain_E192_acc_four_pg
-- name    : AesGcmPlain.E192.acc_four_pg
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:46:54.31338+00:00
-- url     : https://prove2.me/theorems/fd2b7dcf-a0ce-5232-b858-fd10dfb2c50a
-- title:
--   AesGcmPlain.E192.acc_four_pg (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_enc_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_enc_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 kernels aes_gcm_enc_{192,256}_kernel (Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {24,32} true))* by the submitter, written with Claude (machine walk on semantics v2 with a generated segment executor, ported from the enc_128 proof; stepping library adapted from the mission's AesGcmDebianAllFw; two memory lemmas from the sibling decrypt-kernel proof). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_enc_{192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain.E192`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain`):
--
--   ```lean
--   theorem acc_four_pg (L : Layout g m0) {s : State} {k : Nat} (I : At pl ex g m0 21464 k s ∨
--       At pl ex g m0 22232 k s) (hkN : k ≤ g.N) (v : State) (hv : v.vregs.regs 11#5 =
--         G g.H (s.vregs.regs 11#5) [blkOf (s.vregs.regs 4#5), blkOf (s.vregs.regs 5#5),
--           blkOf (s.vregs.regs 6#5), blkOf (s.vregs.regs 7#5)]) :
--       v.vregs.regs 11#5 = g.acc true k
--   ```
--
--   **Definitions.** The statement is written with `AesGcmGh.G`, `AesGcmPlain.LG`, `AesGcmPlain.Layout`, `AesGcmPlain.blkOf`, `AesGcmPlain.E192.At` and `AesGcmPlain.LG.acc` (definitions bundle `PlnG000` of this split).
--
--   **Used by.** The proof of `AesGcmPlain.E192.mid_run_pg` of this split imports it.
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
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}
  {R : BitVec 5 → BitVec 64}

theorem acc_four_pg (L : Layout g m0) {s : State} {k : Nat} (I : At pl ex g m0 21464 k s ∨
    At pl ex g m0 22232 k s) (hkN : k ≤ g.N) (v : State) (hv : v.vregs.regs 11#5 =
      G g.H (s.vregs.regs 11#5) [blkOf (s.vregs.regs 4#5), blkOf (s.vregs.regs 5#5),
        blkOf (s.vregs.regs 6#5), blkOf (s.vregs.regs 7#5)]) :
    v.vregs.regs 11#5 = g.acc true k := by
  sorry

end

end AesGcmPlain.E192
end
