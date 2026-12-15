-- Prove2me | Theorems.hex_ea.hex_5b.Thm_Q812AM3_slowMX_q837l
-- name    : Q812AM3.slowMX_q837l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-15T13:33:52.582157+00:00
-- url     : https://prove2.me/theorems/ea5bc3dd-0566-5c2b-a31a-92a37899a8f5
-- title:
--   Q812AM3.slowMX_q837l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.ml2_allocMetaOk_v4` and `ChachaPolyCt.ml2_nontrivialFreeOk_v2`, carved for this platform from the Lean development *Machine-code proofs of musl mallocng's __malloc_alloc_meta and nontrivial_free contracts (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the statements ChachaPolyCt.ml2_allocMetaOk_v4 and ChachaPolyCt.ml2_nontrivialFreeOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q812AM3`, with `open Arm64 ChachaPolyCt Mng Q812Fr2`, `open Q812C (TR upd fsub64 fsub32)`, `open Q812L2`):
--
--   ```lean
--   theorem slowMX_q837l {k : State → State} (hk : KernelOk k) (c : AC env p s) (hinit : p.st.initDone = 1)
--       (hring : p.st.freeMetaRing = []) (hc0 : p.st.availMetaCount = 0)
--       (hav : p.st.availMetaAreas = 0) (hcb : p.st.ctxBrk = -1#64) {T : Bool → State}
--       (hT : ∀ b, SV (s b) (T b) 0x100bc10#64 (fB (s false).sp) (fM (s b) (fB (s false).sp))
--         (upd (upd (upd (fRX (s b) (X b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5
--           (BitVec.ofNat 64 p.st.availMetaCount)) none (s b).os) :
--       TR k s T (QA env p s)
--   ```
--
--   **Definitions.** The statement is written with `Q812AM3.AC`, `Q812AM3.QA`, `Q812AM3.fB`, `Q812AM3.fM`, `Q812AM3.fRX`, `Q812C.TR`, `Q812C.upd` and `Q812L2.SV` (definitions bundle `Q837L000` of this split).
--
--   **Used by.** The proof of `ChachaPolyCt.ml2_allocMetaOk_v4` of this split imports it.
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
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {X : Bool → BitVec 64}

theorem slowMX_q837l {k : State → State} (hk : KernelOk k) (c : AC env p s) (hinit : p.st.initDone = 1)
    (hring : p.st.freeMetaRing = []) (hc0 : p.st.availMetaCount = 0)
    (hav : p.st.availMetaAreas = 0) (hcb : p.st.ctxBrk = -1#64) {T : Bool → State}
    (hT : ∀ b, SV (s b) (T b) 0x100bc10#64 (fB (s false).sp) (fM (s b) (fB (s false).sp))
      (upd (upd (upd (fRX (s b) (X b) (fB (s false).sp) 1#64) 1#5 0x1011218#64) 19#5 0#64) 0#5
        (BitVec.ofNat 64 p.st.availMetaCount)) none (s b).os) :
    TR k s T (QA env p s) := by
  sorry

end

end Q812AM3
end
