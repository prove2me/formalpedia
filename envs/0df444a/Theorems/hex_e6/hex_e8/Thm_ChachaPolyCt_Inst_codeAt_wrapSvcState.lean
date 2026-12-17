-- Prove2me | Theorems.hex_e6.hex_e8.Thm_ChachaPolyCt_Inst_codeAt_wrapSvcState
-- name    : ChachaPolyCt.Inst.codeAt_wrapSvcState
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:49:56.887648+00:00
-- url     : https://prove2.me/theorems/e6e88c05-fb73-56a3-996e-82e55e1a76e7
-- title:
--   Returning from a system call keeps code in memory
-- statement:
--   For all states `S`, `r`, every base, code and length: if `CodeAt S.mem base code len`, then `CodeAt (wrapSvcState S r).mem base code len`. (`wrapSvcState S r`, the state after `svc #0` at `S` with kernel result `r`, has the memory of `r` unless the result is frozen, in which case it keeps that of `S`; the code is kept in both cases.)
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.codeAt_wrapSvcState {S r : State} {base : BitVec 64} {code : Nat → BitVec 8}
    {len : Nat} (h : Arm64Ct.CodeAt S.mem base code len) :
    Arm64Ct.CodeAt (wrapSvcState S r).mem base code len := by sorry
