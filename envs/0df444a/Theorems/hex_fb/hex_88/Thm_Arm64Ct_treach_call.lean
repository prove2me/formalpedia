-- Prove2me | Theorems.hex_fb.hex_88.Thm_Arm64Ct_treach_call
-- name    : Arm64Ct.treach_call
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:20.740342+00:00
-- url     : https://prove2.me/theorems/fb88b114-7ca5-5dc3-981d-c1efade8fbec
-- title:
--   Lockstep execution across a call to a subroutine with a relational contract
-- statement:
--   A call to a subroutine that satisfies `CtCallOut Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post` can be stepped over in lockstep execution. Suppose both states `T b` are at the subroutine's `entry`, running, loaded (`Loaded`), not already at the call's own stop (`¬ CallStop (T b) (T b)`), and entered as the contract requires (`Env`, `PSTATE.DIT` set, stack pointer 16-byte aligned, return address `x30` in `retSites`, and `Pre p`), and that the two are low-equivalent for the secrets `secIn p`. Suppose also that no running state of a call entered with the stack pointer of `T b` that stays nested meets the stop `St b` (`OuterStop Outer (St b) (T b).sp`). If for every ghost output `w` and every pair `U` of return states (`CallStop (T b) (U b)`) that are loaded, low-equivalent for `secOut p w (T false) (U false)`, and satisfy `Kept (T b) (U b)`, the same `PSTATE.DIT` as `T b`, and `Post p w (T b) (U b)`, we have `TReach prog St U Q`, then `TReach prog St T Q`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about code in memory and lockstep execution; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.treach_call {Loaded Env : State → Prop} {Kept : State → State → Prop}
    {retSites : List (BitVec 64)} {Outer : BitVec 64 → Prop} {prog : Program}
    {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
    {entry : BitVec 64} {P W : Type} {Pre : P → State → Prop}
    {secIn : P → Secrets} {secOut : P → W → State → State → Secrets}
    {Post : P → W → State → State → Prop} {T : Bool → State}
    (hc : CtCallOut Loaded Env Kept retSites Outer prog entry Pre secIn secOut Post) (p : P)
    (hpc : ∀ b, (T b).pc = entry) (hrun : ∀ b, (T b).status = .Running)
    (hil : ∀ b, Loaded (T b)) (hns : ∀ b, ¬ CallStop (T b) (T b))
    (hpre : ∀ b, Env (T b) ∧ (T b).dit = true ∧ (T b).sp.toNat % 16 = 0 ∧
      (T b).regs.read 30 ∈ retSites ∧ Pre p (T b))
    (hlow : LowEq (secIn p) (T false) (T true))
    (hst : ∀ b, OuterStop Outer (St b) (T b).sp)
    (h : ∀ (w : W) (U : Bool → State), (∀ b, CallStop (T b) (U b)) → (∀ b, Loaded (U b)) →
      LowEq (secOut p w (T false) (U false)) (U false) (U true) →
      (∀ b, Kept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ Post p w (T b) (U b)) →
      TReach prog St U Q) :
    TReach prog St T Q := by sorry
