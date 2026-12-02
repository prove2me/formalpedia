-- Prove2me | Theorems.hex_fb.hex_1f.Thm_AesGcmPlain_D256_out_blk_pd
-- name    : AesGcmPlain.D256.out_blk_pd
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T08:58:12.814518+00:00
-- url     : https://prove2.me/theorems/fb1f5978-eb9c-52c3-8183-b1b71a01de8b
-- title:
--   AesGcmPlain.D256.out_blk_pd (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false))* by the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676). The statement and its proof are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmPlain.D256`, with `open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk`, `open AesGcmDebianAll`, `open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmPlain`):
--
--   ```lean
--   theorem out_blk_pd (L : Layout g m0) (h10 : g.nr = 14) (c : BitVec 128) (j : Nat) (hj : j < g.N)
--       (hc : leBytes 16 c = xb g j) :
--       leBytes 16 (c ^^^ aesPre 14 (Kv g m0) (ctrW g.c0 j) ^^^ Kv g m0 14) = (g.y.drop (16 * j)).take 16
--   ```
--
--   **Definitions.** The statement is written with `AesGcmPlain.LG`, `AesGcmPlain.Layout`, `AesGcmPlain.aesPre`, `AesGcmPlain.ctrW`, `AesGcmPlain.D256.Kv`, `AesGcmPlain.D256.xb`, `AesGcmPlain.LG.nr` and `AesGcmPlain.LG.y` (definitions bundle `PlnD000` of this split).
--
--   **Used by.** The proofs of `AesGcmPlain.D256.c1_step_pd`, `AesGcmPlain.D256.c2_step_pd`, `AesGcmPlain.D256.fb_step_pd`, `AesGcmPlain.D256.loop_run_pd`, `AesGcmPlain.D256.mid_run_pd`, `AesGcmPlain.D256.tail_run_pd` and `AesGcmPlain.D256.tc_start_pd` of this split import it.
-- source:
--   the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676), Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU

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
import Definitions.hex_cb.hex_7b.Def_PlnD000

section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem out_blk_pd (L : Layout g m0) (h10 : g.nr = 14) (c : BitVec 128) (j : Nat) (hj : j < g.N)
    (hc : leBytes 16 c = xb g j) :
    leBytes 16 (c ^^^ aesPre 14 (Kv g m0) (ctrW g.c0 j) ^^^ Kv g m0 14) = (g.y.drop (16 * j)).take 16 := by
  sorry

end

end AesGcmPlain.D256
end
