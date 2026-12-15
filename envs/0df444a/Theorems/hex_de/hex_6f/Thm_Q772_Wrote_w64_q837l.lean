-- Prove2me | Theorems.hex_de.hex_6f.Thm_Q772_Wrote_w64_q837l
-- name    : Q772.Wrote.w64_q837l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-15T13:30:32.24729+00:00
-- url     : https://prove2.me/theorems/de6f9c05-b8db-59dc-8494-96f4a108064c
-- title:
--   Q772.Wrote.w64_q837l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.ml2_allocMetaOk_v4` and `ChachaPolyCt.ml2_nontrivialFreeOk_v2`, carved for this platform from the Lean development *Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q772`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem Wrote.w64_q837l {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 64)
--       (ha : InSet A a 8) (h : RwN m a 8) : Wrote A m (m.write64 a v)
--   ```
--
--   **Definitions.** The statement is written with `Q772.InSet`, `Q772.RwN` and `Q772.Wrote` (definitions bundle `Q837L000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyCt.ml2_allocMetaOk_v4`, `ChachaPolyCt.ml2_nontrivialFreeOk_v2`, `Q812AM3.b1OkX_q837l`, `Q812AM3.b1Ok_q837l`, `Q812AM3.b2OkX_q837l`, `Q812AM3.fM_wrote_q837l`, `Q812AM3.mRun_q837l`, `Q812AM3.rM1_u64_q837l`, `Q812AM3.rM1_wrote_q837l`, `Q812AM3.slowK_of_q837l`, `Q812AM3.slowTail_q837l`, `Q812AM3.u64_w64_q837l`, `Q812NF.nf_of_obl_q837l` and `Q812NF.nz6_all_q837l` of this split import it.
-- source:
--   the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model), Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved; after the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_80.hex_40.Def_Q837L000

section

open Arm64 ChachaPolyCt

namespace Q772

theorem Wrote.w64_q837l {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 64)
    (ha : InSet A a 8) (h : RwN m a 8) : Wrote A m (m.write64 a v) := by
  sorry

end Q772
end
