-- Prove2me | Theorems.hex_fe.hex_4a.Thm_Q850_Vec_vec_rest_q850v
-- name    : Q850.Vec.vec_rest_q850v
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T21:37:34.243901+00:00
-- url     : https://prove2.me/theorems/fe4ab5a5-bdae-5dc7-add3-ff35e1b6506d
-- title:
--   Q850.Vec.vec_rest_q850v (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.DrvTok.cmd_sealv_v3`, `ChachaPolyCt.DrvTok.cmd_openv_v3` and `ChachaPolyCt.DrvTok.cmd_openvd_v3`, carved for this platform from the Lean development *Machine-code proofs of the driver commands sealv, openv and openvd (DrvTok.cmd_sealv_v3, cmd_openv_v3, cmd_openvd_v3) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of the driver's do_vec code, its list parser, secret reads, EVP_AEAD vectored call, output writes and frees, on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.DrvTok.cmd_sealv_v3, ChachaPolyCt.DrvTok.cmd_openv_v3 and ChachaPolyCt.DrvTok.cmd_openvd_v3 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q850.Vec`, with `open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok`):
--
--   ```lean
--   theorem vec_rest_q850v {k : State → State} (hk : KernelOk k)
--       {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
--       {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
--       {C : HeapEnv → BitVec 64 → Ctx → State → Prop}
--       (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
--       (hO : OsslOk (kernelProgram k) H) (hC : CtxOk (kernelProgram k) H E C)
--       {env : HeapEnv} {p : DrvArgs} {s : Bool → State} (he : TokEntry H E C env p s)
--       (hsp : ∀ b, StdinPos p (s b)) {kind : Nat} {vs : List Nat} {j : Nat} {Y : Bool → State}
--       (hF : VF p s Y kind vs j)
--       (hret : ∀ (W : Bool → State) (p' : DrvArgs), VRet H E C env p s W p' →
--         TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s)) :
--       TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s)
--   ```
--
--   **Definitions.** The statement is written with `Q810D.TokGoalX`, `Q850.Vec.VF` and `Q850.Vec.VRet` (definitions bundle `Q850V000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyCt.DrvTok.cmd_openv_v3`, `ChachaPolyCt.DrvTok.cmd_openvd_v3` and `ChachaPolyCt.DrvTok.cmd_sealv_v3` of this split import it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of the driver's do_vec code, its list parser, secret reads, EVP_AEAD vectored call, output writes and frees, on the arm64-semantics v0.80.0 model), Machine-code proofs of the driver commands sealv, openv and openvd (DrvTok.cmd_sealv_v3, cmd_openv_v3, cmd_openvd_v3) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.DrvTok.cmd_sealv_v3, ChachaPolyCt.DrvTok.cmd_openv_v3 and ChachaPolyCt.DrvTok.cmd_openvd_v3 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
import Definitions.hex_ce.hex_30.Def_ChachaPolyCt_DrvTok
import Definitions.hex_30.hex_68.Def_ChachaPolyCt_DrvTok_v2
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_9b.hex_fb.Def_ChachaPolyCt_Sys_v2
import Definitions.hex_54.hex_0b.Def_Q850V000

section

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Vec

theorem vec_rest_q850v {k : State → State} (hk : KernelOk k)
    {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
    {C : HeapEnv → BitVec 64 → Ctx → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hO : OsslOk (kernelProgram k) H) (hC : CtxOk (kernelProgram k) H E C)
    {env : HeapEnv} {p : DrvArgs} {s : Bool → State} (he : TokEntry H E C env p s)
    (hsp : ∀ b, StdinPos p (s b)) {kind : Nat} {vs : List Nat} {j : Nat} {Y : Bool → State}
    (hF : VF p s Y kind vs j)
    (hret : ∀ (W : Bool → State) (p' : DrvArgs), VRet H E C env p s W p' →
      TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s) := by
  sorry

end Q850.Vec
end
