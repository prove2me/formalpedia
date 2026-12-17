-- Prove2me | Theorems.hex_f5.hex_fd.Thm_ChachaPolyCt_Inst_treach_svc
-- name    : ChachaPolyCt.Inst.treach_svc
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:51:01.220847+00:00
-- url     : https://prove2.me/theorems/f5fdb750-5b40-5916-bd42-b3492373ab65
-- title:
--   One lockstep `svc #0` step under a deterministic kernel
-- statement:
--   For a kernel `k`, stops `St`, a pair `S` and a postcondition `Q`: suppose code `code` of length `len` sits at a 4-byte-aligned `base` without wrapping (`base.toNat + len ≤ 2^64`), both states hold it, are running with `PSTATE.DIT` set (`GoodAt base code len S`), and are at `pcv = base + o` for a multiple `o` of 4 with `o + 4 ≤ len`, where the word decodes to `svc #0`; neither is at its stop; and the system-call effects `linuxSvcEffects (S b) (wrapSvcState (S b) (k (S b)))` of both are the same clean list `eff`. Then `TReach (kernelProgram k) St (fun b => wrapSvcState (S b) (k (S b))) Q` implies `TReach (kernelProgram k) St S Q`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about system calls under a deterministic kernel; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.treach_svc {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
    {Q : (Bool → State) → Prop} {base : BitVec 64} {code : Nat → BitVec 8} {len : Nat}
    (hal : base.toNat % 4 = 0) (hlen : base.toNat + len ≤ 2 ^ 64)
    (pcv : BitVec 64) (o : Nat) (eff : List Effect)
    (hdec : decode (Arm64Ct.codeWord code o) = some (.system false 0#16))
    (ha : pcv = base + BitVec.ofNat 64 o) (ho : o + 4 ≤ len) (h4 : o % 4 = 0)
    (hg : Arm64Ct.GoodAt base code len S) (hpc : ∀ b, (S b).pc = pcv)
    (hns : ∀ b, ¬ St b (S b))
    (he : ∀ b, linuxSvcEffects (S b) (wrapSvcState (S b) (k (S b))) = eff)
    (hc : Arm64Ct.Clean eff)
    (h : Arm64Ct.TReach (kernelProgram k) St (fun b => wrapSvcState (S b) (k (S b))) Q) :
    Arm64Ct.TReach (kernelProgram k) St S Q := by sorry
