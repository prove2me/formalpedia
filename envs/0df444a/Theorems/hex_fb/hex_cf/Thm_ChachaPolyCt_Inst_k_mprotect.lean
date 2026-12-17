-- Prove2me | Theorems.hex_fb.hex_cf.Thm_ChachaPolyCt_Inst_k_mprotect
-- name    : ChachaPolyCt.Inst.k_mprotect
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:50:08.992482+00:00
-- url     : https://prove2.me/theorems/fbcfcd73-7294-5a0d-99d4-a7a6e383dda8
-- title:
--   A deterministic kernel answers `mprotect` as the semantics does
-- statement:
--   If `KernelOk k` and `s.regs.read 8 = 226`, then `k s = execMprotect s`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about system calls under a deterministic kernel; ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.k_mprotect {k : State → State} (hk : Arm64Ct.KernelOk k) (s : State)
    (h8 : s.regs.read 8 = 226#64) : k s = execMprotect s := by sorry
