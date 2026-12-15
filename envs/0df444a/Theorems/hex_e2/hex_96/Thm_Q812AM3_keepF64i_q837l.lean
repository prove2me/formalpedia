-- Prove2me | Theorems.hex_e2.hex_96.Thm_Q812AM3_keepF64i_q837l
-- name    : Q812AM3.keepF64i_q837l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-15T13:32:41.782761+00:00
-- url     : https://prove2.me/theorems/e2968444-8ea0-5196-90e3-217fc9e7c56a
-- title:
--   Q812AM3.keepF64i_q837l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.ml2_allocMetaOk_v4` and `ChachaPolyCt.ml2_nontrivialFreeOk_v2`, carved for this platform from the Lean development *Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q812AM3`, with `open Arm64 ChachaPolyCt Mng Q812Fr2`, `open Q812C (TR upd fsub64 fsub32)`, `open Q812L2`, `open Q812CF4 (Ag ML)`):
--
--   ```lean
--   theorem keepF64i_q837l (c : AC env p s) (b : Bool) {x v : BitVec 64}
--       (hx : ∀ i, i < 8 → InImage (x + BitVec.ofNat 64 i)) (h : U64At (s b).mem x v) :
--       U64At (fM (s b) (fB (s false).sp)) x v
--   ```
--
--   **Definitions.** The statement is written with `Q812AM3.AC`, `Q812AM3.fB` and `Q812AM3.fM` (definitions bundle `Q837L000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyCt.ml2_allocMetaOk_v4`, `Q812AM3.ctxF_q837l`, `Q812AM3.slowK_of_q837l`, `Q812AM3.slowMX_q837l` and `Q812AM3.slowM_q837l` of this split import it.
-- source:
--   the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model), Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved; after the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000

section

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem keepF64i_q837l (c : AC env p s) (b : Bool) {x v : BitVec 64}
    (hx : ∀ i, i < 8 → InImage (x + BitVec.ofNat 64 i)) (h : U64At (s b).mem x v) :
    U64At (fM (s b) (fB (s false).sp)) x v := by
  sorry

end

end Q812AM3
end
