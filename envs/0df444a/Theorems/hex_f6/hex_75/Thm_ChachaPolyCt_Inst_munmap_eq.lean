-- Prove2me | Theorems.hex_f6.hex_75.Thm_ChachaPolyCt_Inst_munmap_eq
-- name    : ChachaPolyCt.Inst.munmap_eq
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:50:42.267592+00:00
-- url     : https://prove2.me/theorems/f675c6d1-7e93-5d2d-8021-d20225bd9a73
-- title:
--   `munmap` gives the same result on states with the same placement view
-- statement:
--   If `PlacementView s₁ s₂`, then `execMunmap s₁` and `execMunmap s₂` have the same `x0` and the same status.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about system calls under a deterministic kernel; ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.munmap_eq {s₁ s₂ : State} (h : Arm64Ct.PlacementView s₁ s₂) :
    (execMunmap s₁).regs.read 0 = (execMunmap s₂).regs.read 0 ∧
      (execMunmap s₁).status = (execMunmap s₂).status := by sorry
