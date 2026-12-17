-- Prove2me | Theorems.hex_e4.hex_aa.Thm_ChachaPolyCt_Inst_step_of_ra
-- name    : ChachaPolyCt.Inst.step_of_ra
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:47:58.474166+00:00
-- url     : https://prove2.me/theorems/e4aabd07-25f6-58d7-8aad-fdd3e8ccd2ea
-- title:
--   One lockstep instruction step of the executable past every return address
-- statement:
--   As `step_of_sp_lt`, with the stack-pointer hypothesis replaced by: for some natural number `c ≤ (0x1001000 + o).toNat`, the return address of each `s b` is below `c`, and each `S b` has stack pointer at most that of `s b`. Then lockstep execution of `T` to the nested stops of `s` gives that of `S`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about lockstep execution, nesting and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.step_of_ra {k : State → State} {s S T : Bool → State} {Q : (Bool → State) → Prop}
    (o : Nat) (i : Instr) (eff : List Effect) (c : Nat)
    (hdec : decode (Arm64Ct.codeWord scriptElfAt o) = some i) (ho : o + 4 ≤ 0xe000)
    (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hm : ¬ InMain (0x1001000#64 + BitVec.ofNat 64 o))
    (hpcv : c ≤ (0x1001000#64 + BitVec.ofNat 64 o).toNat)
    (hra : ∀ b, ((s b).regs.read 30).toNat < c)
    (hg : Arm64Ct.GoodAt 0x1001000#64 scriptElfAt 0xe000 S)
    (hpc : ∀ b, (S b).pc = 0x1001000#64 + BitVec.ofNat 64 o)
    (hsp : ∀ b, (S b).sp.toNat ≤ (s b).sp.toNat)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b)) T Q) :
    Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b)) S Q := by sorry
