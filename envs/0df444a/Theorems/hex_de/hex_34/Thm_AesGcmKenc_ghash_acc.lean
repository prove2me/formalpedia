-- Prove2me | Theorems.hex_de.hex_34.Thm_AesGcmKenc_ghash_acc
-- name    : AesGcmKenc.ghash_acc
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T20:35:42.878522+00:00
-- url     : https://prove2.me/theorems/de34c7ae-f8db-5c21-bb54-42cd563ccd12
-- title:
--   AesGcmKenc.ghash_acc (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 16 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The statement and its proof are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `AesGcmKenc`, with `open Arm64 Arm64.Obj AesGcmFw AesGcmDebian Sp80038D`):
--
--   ```lean
--   theorem ghash_acc {g : LG} {m0 : Memory} (L : Layout g m0) :
--       ghashFrom g.H g.xi g.y = bytesOfBlock (g.acc g.N)
--   ```
--
--   **Definitions.** The statement is written with `AesGcmKenc.LG`, `AesGcmKenc.Layout`, `AesGcmKenc.LG.acc` and `AesGcmKenc.LG.y` (definitions bundle `Ke128B000` of this split).
--
--   **Used by.** The proof of `AesGcmKenc.main_nonempty` of this split imports it.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_128_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 16 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_da.hex_f0.Def_AesGcmDebian_InputNoWrap
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_85.hex_fb.Def_Ke128B000

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKenc

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian Sp80038D

theorem ghash_acc {g : LG} {m0 : Memory} (L : Layout g m0) :
    ghashFrom g.H g.xi g.y = bytesOfBlock (g.acc g.N) := by
  sorry

end AesGcmKenc
end
