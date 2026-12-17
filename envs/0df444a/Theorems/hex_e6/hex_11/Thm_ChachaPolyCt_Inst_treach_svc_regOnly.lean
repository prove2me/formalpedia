-- Prove2me | Theorems.hex_e6.hex_11.Thm_ChachaPolyCt_Inst_treach_svc_regOnly
-- name    : ChachaPolyCt.Inst.treach_svc_regOnly
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:51:06.1155+00:00
-- url     : https://prove2.me/theorems/e6118926-258f-5e9b-ae27-cf809422022b
-- title:
--   One lockstep register-only system call
-- statement:
--   As `treach_svc`, with the hypothesis on effects replaced by: both states have `x8 = nr` for a register-only call `nr` (`RegOnly nr`), `ArgEq (S false) (S true)`, the kernel's results have the same `x0` and are both running.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about system calls under a deterministic kernel; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_71.hex_55.Def_ChachaPolyCt_Inst

open Arm64 Arm64Ct ChachaPolyCt.Inst

theorem ChachaPolyCt.Inst.treach_svc_regOnly {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
    {Q : (Bool → State) → Prop} {base : BitVec 64} {code : Nat → BitVec 8} {len : Nat}
    (hal : base.toNat % 4 = 0) (hlen : base.toNat + len ≤ 2 ^ 64)
    (pcv : BitVec 64) (o : Nat) (nr : BitVec 64) (hnro : RegOnly nr)
    (hdec : decode (Arm64Ct.codeWord code o) = some (.system false 0#16))
    (ha : pcv = base + BitVec.ofNat 64 o) (ho : o + 4 ≤ len) (h4 : o % 4 = 0)
    (hg : Arm64Ct.GoodAt base code len S) (hpc : ∀ b, (S b).pc = pcv)
    (hns : ∀ b, ¬ St b (S b))
    (hnr : ∀ b, (S b).regs.read 8 = nr) (harg : ArgEq (S false) (S true))
    (hret : (k (S false)).regs.read 0 = (k (S true)).regs.read 0)
    (hrun : ∀ b, (k (S b)).status = .Running)
    (h : Arm64Ct.TReach (kernelProgram k) St (fun b => wrapSvcState (S b) (k (S b))) Q) :
    Arm64Ct.TReach (kernelProgram k) St S Q := by sorry
