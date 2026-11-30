-- Prove2me | Theorems.hex_e1.hex_d5.Thm_AesGcmKenc256_sim_chain_e256
-- name    : AesGcmKenc256.sim_chain_e256
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:40:06.467562+00:00
-- url     : https://prove2.me/theorems/e1d53b6b-7dba-4752-a42c-79128b47b754
-- title:
--   AesGcmKenc256.sim_chain_e256 (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc256`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian`):
--
--   ```lean
--   theorem sim_chain_e256 {B : List (BitVec 5)} {Q : State → Prop} {s0 : State} :
--       ∀ (is : List Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) (s : State),
--         Sim B is d d' acc → (∀ a ∈ acc, Perm0 s0 a) → Rel B s0 d s →
--         (Rel B s0 d' (runI is s) → Q (runI is s)) → chain Q is s
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc256.Acc`, `AesGcmKenc256.Perm0`, `AesGcmKenc256.Rel`, `AesGcmKenc256.Sim` and `AesGcmKenc256.runI` (definitions bundle `Ke256B000` of this split); `AesGcmKenc256.chain` (definitions bundle `Ke256B002` of this split).
--
--   **Used by.** The proofs of `AesGcmKenc256.chainBodyT_e256`, `AesGcmKenc256.chainHead_e256`, `AesGcmKenc256.chainTailT_e256`, `AesGcmKenc256.from_cc1_e256`, `AesGcmKenc256.from_cc3_e256`, `AesGcmKenc256.from_cc5_e256`, `AesGcmKenc256.from_cc7_e256`, `AesGcmKenc256.run_mid_e256`, `AesGcmKenc256.run_s7_e256` and `AesGcmKenc256.tail_run_fix_e256` of this split import it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_256_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 32 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_24.hex_2c.Def_Ke256B002

section

set_option autoImplicit false

namespace AesGcmKenc256

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

theorem sim_chain_e256 {B : List (BitVec 5)} {Q : State → Prop} {s0 : State} :
    ∀ (is : List Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) (s : State),
      Sim B is d d' acc → (∀ a ∈ acc, Perm0 s0 a) → Rel B s0 d s →
      (Rel B s0 d' (runI is s) → Q (runI is s)) → chain Q is s
  := by
  sorry

end AesGcmKenc256
end
