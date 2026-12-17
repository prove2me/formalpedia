-- Prove2me | Theorems.hex_de.hex_73.Thm_Q798_Init_new_args_q853x
-- name    : Q798.Init.new_args_q853x
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T17:07:53.784493+00:00
-- url     : https://prove2.me/theorems/de73cf0e-d058-562b-b853-072428ae7c24
-- title:
--   Q798.Init.new_args_q853x (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2`, carved for this platform from the Lean development *Machine-code proof of the EVP_AEAD_CTX API (M16, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q798.Init`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem new_args_q853x (hA : ApiPre HInv EInv env p (newShape p) s) :
--       s.regs.read 0#5 = aeadAddr p.ae ∧ s.regs.read 1#5 = p.key.1 ∧ s.regs.read 2#5 = len64 p.key.2 ∧
--         s.regs.read 3#5 = len64 p.k1 ∧ ∀ i : BitVec 5, i.toNat < 4 → ¬ p.sec.regs i
--   ```
--
--   **Used by.** The proofs of `Q798.Init.ctx_new_q853x` and `Q798.Init.new_pro_q853x` of this split import it.
-- source:
--   the submitter, written with Claude (symbolic execution of the AArch64 code of the BoringSSL ChaCha20-Poly1305 EVP_AEAD glue on the arm64-semantics v0.80.0 model), Machine-code proof of the EVP_AEAD_CTX API (M16, heap-repair form) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestone ChachaPolyCt.exists_ctxOk_of_heapOk_errOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : State}

theorem new_args_q853x (hA : ApiPre HInv EInv env p (newShape p) s) :
    s.regs.read 0#5 = aeadAddr p.ae ∧ s.regs.read 1#5 = p.key.1 ∧ s.regs.read 2#5 = len64 p.key.2 ∧
      s.regs.read 3#5 = len64 p.k1 ∧ ∀ i : BitVec 5, i.toNat < 4 → ¬ p.sec.regs i := by
  sorry

end

end Q798.Init
end
