-- Prove2me | Theorems.hex_f2.hex_47.Thm_ChachaPolyCt_Inst_not_callStop_of_ne
-- name    : ChachaPolyCt.Inst.not_callStop_of_ne
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:50:54.911435+00:00
-- url     : https://prove2.me/theorems/f2471857-8014-57e7-87d1-1135e318aec3
-- title:
--   A state whose program counter is not its return address is not its own call stop
-- statement:
--   If `u` is running and `u.pc ≠ u.regs.read 30`, then `¬ CallStop u u`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about lockstep execution, nesting and low equivalence; ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.not_callStop_of_ne {u : State} (hrun : u.status = .Running)
    (hne : u.pc ≠ u.regs.read 30) : ¬ Arm64Ct.CallStop u u := by sorry
