-- Prove2me | Theorems.hex_e3.hex_d4.Thm_Q812AS_VM_VX_grpMapX_of_q851l
-- name    : Q812AS.VM.VX.grpMapX_of_q851l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T14:13:55.482093+00:00
-- url     : https://prove2.me/theorems/e3d4e74f-5ace-5b7f-a432-cba3dd13e9e6
-- title:
--   Q812AS.VM.VX.grpMapX_of_q851l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.ml2_allocSlotOk_v3`, carved for this platform from the Lean development *Machine-code proof of musl mallocng's alloc_slot contract (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the statement ChachaPolyCt.ml2_allocSlotOk_v3 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q812AS.VM.VX`, with `open Arm64 ChachaPolyCt Mng Q812Fr2`):
--
--   ```lean
--   theorem grpMapX_of_q851l (hk : Arm64Ct.KernelOk k) (hRt : GrpMRet k env NI Q) (hSW : GrpMSW k env NI Q) :
--       VK.X.GrpMapX k env NI Q
--   ```
--
--   **Definitions.** The statement is written with `Q812AS.NIT`, `Q812AS.VK.QT`, `Q812AS.VK.X.GrpMapX`, `Q812AS.VM.VX.GrpMRet` and `Q812AS.VM.VX.GrpMSW` (definitions bundle `Q851L000` of this split).
--
--   **Used by.** The proof of `Q812AS.allocSlot_dev29_q851l` of this split imports it.
-- source:
--   the submitter, written with Claude (symbolic execution of musl 1.2.5 mallocng's AArch64 code on the arm64-semantics v0.80.0 model), Machine-code proof of musl mallocng's alloc_slot contract (level 2 of the heap milestone of the BoringSSL ChaCha20-Poly1305 constant-time mission, AArch64, arm64-semantics v0.80.0), carved; after the statement ChachaPolyCt.ml2_allocSlotOk_v3 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_9a.hex_61.Def_ChachaPolyCt_StateInvTrim
import Definitions.hex_a2.hex_13.Def_Q851L000

section

open Arm64 ChachaPolyCt Mng Q812Fr2

namespace Q812AS.VM.VX

section
variable {k : State → State} {env : HeapEnv} {NI : NIT} {Q : VK.QT}

theorem grpMapX_of_q851l (hk : Arm64Ct.KernelOk k) (hRt : GrpMRet k env NI Q) (hSW : GrpMSW k env NI Q) :
    VK.X.GrpMapX k env NI Q := by
  sorry

end

end Q812AS.VM.VX
end
