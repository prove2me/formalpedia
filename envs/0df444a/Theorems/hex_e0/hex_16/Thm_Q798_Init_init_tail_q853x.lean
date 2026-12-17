-- Prove2me | Theorems.hex_e0.hex_16.Thm_Q798_Init_init_tail_q853x
-- name    : Q798.Init.init_tail_q853x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T17:17:45.173712+00:00
-- url     : https://prove2.me/theorems/e0164d11-955a-5247-86e5-99dcda9778a5
-- title:
--   Q798.Init.init_tail_q853x (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2`, carved for this platform from the Lean development *Machine-code proof of the EVP_AEAD_CTX API (M16, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q798.Init`, with `open Arm64 ChachaPolyCt`, `open Q789 Q789.SealErr Q791.Ctx`):
--
--   ```lean
--   theorem init_tail_q853x {k : State → State}
--       {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
--       {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
--       (hH : HeapOk_v2 (kernelProgram k) HInv)
--       {env : HeapEnv} {p : ApiArgs} {s₁ s₂ : State}
--       (hpre : ∀ b, InitPre HInv EInv env p (pair s₁ s₂ b))
--       (hlow : LowEq p.sec (pair s₁ s₂ false) (pair s₁ s₂ true))
--       (hdec : decide (p.key.2 = 32 ∧ p.k1 ≤ 16) = false)
--       {B : BitVec 64} (hB : B = (pair s₁ s₂ false).sp - 32#64)
--       {T : Bool → State} {Y : Secrets} {w : Live × List (BitVec 32)}
--       (tL : ∀ b, ImageLoaded (T b)) (tR : ∀ b, (T b).status = .Running)
--       (tD : ∀ b, (T b).dit = true) (tP : ∀ b, (T b).pc = 0x10052cc#64) (tS : ∀ b, (T b).sp = B)
--       (t19 : ∀ b, (T b).regs.read 19#5 = p.q)
--       (tK : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 28 →
--         (T b).regs.read i = (pair s₁ s₂ b).regs.read i)
--       (tV : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
--         ((T b).vregs.read i).extractLsb' 0 64 = ((pair s₁ s₂ b).vregs.read i).extractLsb' 0 64)
--       (tM0 : ∀ b, (T b).mem.read64 B = (pair s₁ s₂ b).regs.read 29#5)
--       (tM8 : ∀ b, (T b).mem.read64 (B + 8#64) = (pair s₁ s₂ b).regs.read 30#5)
--       (tM16 : ∀ b, (T b).mem.read64 (B + 0x10#64) = (pair s₁ s₂ b).regs.read 19#5)
--       (tPerm : ∀ b a, (stackBelow p.stackLo (pair s₁ s₂ false).sp a ∨ CtxObj p.q a) →
--         (T b).mem.perm a = (pair s₁ s₂ b).mem.perm a ∧
--           (T b).mem.vmMeta a = (pair s₁ s₂ b).mem.vmMeta a)
--       (hlT : LowEq Y (T false) (T true)) (hY31 : ¬ p.sec.regs 31#5 → ¬ Y.regs 31#5)
--       (hYm : ∀ a, Y.mem a → p.sec.mem a ∨ stackBelow p.stackLo (pair s₁ s₂ false).sp a ∨
--         CtxObj p.q a)
--       (hfin : ∀ b S', Quiet (GWO p (initShape p) (pair s₁ s₂ b)) (T b) S' →
--         AbiReturn (pair s₁ s₂ b) S' →
--         ApiPost HInv EInv env p (initShape p) [] w (pair s₁ s₂ b) S' ∧ EnvKept (pair s₁ s₂ b) S') :
--       Reach k (pair s₁ s₂) T (InitQ HInv EInv env p (pair s₁ s₂))
--   ```
--
--   **Definitions.** The statement is written with `Q789.Quiet`, `Q789.Reach`, `Q791.Ctx.GWO`, `Q791.Ctx.pair`, `Q798.Init.InitPre` and `Q798.Init.InitQ` (definitions bundle `Q853X000` of this split).
--
--   **Used by.** The proofs of `Q798.Init.ctx_init_q853x` and `Q798.Init.init_pathA_q853x` of this split import it.
-- source:
--   the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model), Machine-code proof of the EVP_AEAD_CTX API (M16, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_c0.hex_8d.Def_Q853X000

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

set_option maxHeartbeats 8000000 in
theorem init_tail_q853x {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv)
    {env : HeapEnv} {p : ApiArgs} {s₁ s₂ : State}
    (hpre : ∀ b, InitPre HInv EInv env p (pair s₁ s₂ b))
    (hlow : LowEq p.sec (pair s₁ s₂ false) (pair s₁ s₂ true))
    (hdec : decide (p.key.2 = 32 ∧ p.k1 ≤ 16) = false)
    {B : BitVec 64} (hB : B = (pair s₁ s₂ false).sp - 32#64)
    {T : Bool → State} {Y : Secrets} {w : Live × List (BitVec 32)}
    (tL : ∀ b, ImageLoaded (T b)) (tR : ∀ b, (T b).status = .Running)
    (tD : ∀ b, (T b).dit = true) (tP : ∀ b, (T b).pc = 0x10052cc#64) (tS : ∀ b, (T b).sp = B)
    (t19 : ∀ b, (T b).regs.read 19#5 = p.q)
    (tK : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 28 →
      (T b).regs.read i = (pair s₁ s₂ b).regs.read i)
    (tV : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
      ((T b).vregs.read i).extractLsb' 0 64 = ((pair s₁ s₂ b).vregs.read i).extractLsb' 0 64)
    (tM0 : ∀ b, (T b).mem.read64 B = (pair s₁ s₂ b).regs.read 29#5)
    (tM8 : ∀ b, (T b).mem.read64 (B + 8#64) = (pair s₁ s₂ b).regs.read 30#5)
    (tM16 : ∀ b, (T b).mem.read64 (B + 0x10#64) = (pair s₁ s₂ b).regs.read 19#5)
    (tPerm : ∀ b a, (stackBelow p.stackLo (pair s₁ s₂ false).sp a ∨ CtxObj p.q a) →
      (T b).mem.perm a = (pair s₁ s₂ b).mem.perm a ∧
        (T b).mem.vmMeta a = (pair s₁ s₂ b).mem.vmMeta a)
    (hlT : LowEq Y (T false) (T true)) (hY31 : ¬ p.sec.regs 31#5 → ¬ Y.regs 31#5)
    (hYm : ∀ a, Y.mem a → p.sec.mem a ∨ stackBelow p.stackLo (pair s₁ s₂ false).sp a ∨
      CtxObj p.q a)
    (hfin : ∀ b S', Quiet (GWO p (initShape p) (pair s₁ s₂ b)) (T b) S' →
      AbiReturn (pair s₁ s₂ b) S' →
      ApiPost HInv EInv env p (initShape p) [] w (pair s₁ s₂ b) S' ∧ EnvKept (pair s₁ s₂ b) S') :
    Reach k (pair s₁ s₂) T (InitQ HInv EInv env p (pair s₁ s₂)) := by
  sorry

end Q798.Init
end
