-- Prove2me | Theorems.hex_f5.hex_00.Thm_ChachaPolyCt_Inst_ctCall_post_mono
-- name    : ChachaPolyCt.Inst.ctCall_post_mono
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:51:04.742552+00:00
-- url     : https://prove2.me/theorems/f500a0e3-f665-5f0f-a114-2493855f86eb
-- title:
--   A callee contract with a weaker postcondition
-- statement:
--   If `CtCall Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post` and `Post p s₀ s` implies `Post' p s₀ s` for all `p`, `s₀`, `s`, then the same contract holds with `Post'` for `Post`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about lockstep execution, nesting and low equivalence; ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.ctCall_post_mono {Loaded Env : State → Prop} {Kept : State → State → Prop}
    {retSites : List (BitVec 64)} {Outer : BitVec 64 → Prop} {prog : Program} {entry : BitVec 64}
    {P : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → State → State → Secrets} {Post Post' : P → State → State → Prop}
    (h : Arm64Ct.CtCall Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post)
    (hm : ∀ p s₀ s, Post p s₀ s → Post' p s₀ s) :
    Arm64Ct.CtCall Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post' := by sorry
