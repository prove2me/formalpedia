-- Prove2me | Theorems.hex_f4.hex_e9.Thm_Q783_at7c_of_q809l
-- name    : Q783.at7c_of_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:38:16.175034+00:00
-- url     : https://prove2.me/theorems/f4e9a06e-f135-5876-9b11-22ce50de1d65
-- title:
--   Q783.at7c_of_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q783`, with `open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772`):
--
--   ```lean
--   theorem at7c_of_q809l {ra keyp : BitVec 64} (hE : Ctx p sp0 E ra) (R : Bool → RegFile)
--       (M : Bool → Memory) (ps : Bool → PState)
--       (hR : ∀ b (i : BitVec 5), 24 < i.toNat → i.toNat ≠ 29 → (R b).read i = (E b).regs.read i)
--       (h19 : ∀ b, (R b).read 19 = keyp) (h20 : ∀ b, (R b).read 20 = p.arg.out)
--       (h21 : ∀ b, (R b).read 21 = p.arg.inp) (h22 : ∀ b, (R b).read 22 = len64 p.arg.n)
--       (h29 : ∀ b, (R b).read 29 = sp0 - 0x40#64)
--       (h5 : ∀ b, ((R b).read 5).setWidth 32 = p.arg.ctr)
--       (hw : ∀ b, Wrote (stackBelow p.stackLo sp0) (E b).mem (M b))
--       (hsave : ∀ b, SaveOk sp0 (E b) (M b))
--       (hnc : ∀ b, readBytes (M b) (sp0 - 0x4c#64) 12 = readBytes (E b).mem p.arg.nonce 12)
--       (hkey : ∀ b, BufDisjoint (p.arg.out, p.arg.n) (p.arg.key, 32) →
--         readBytes (M b) keyp 32 = readBytes (E b).mem p.arg.key 32)
--       (hkp : keyp = p.arg.key ∨ keyp = sp0 - 0x70#64)
--       (hcw : ∀ b, readLe (M b) (sp0 - 0x50#64) 4 = p.arg.ctr.toNat) :
--       At7c p sp0 E (tw (fun b => { E b with sp := sp0 - 0x70#64 }) R M 0x1004c7c#64 ps) keyp
--   ```
--
--   **Definitions.** The statement is written with `Q772.Wrote`, `Q783.At7c`, `Q783.Ctx`, `Q783.SaveOk` and `Q783.tw` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proof of `Q783.pro_ok_q809l` of this split imports it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

section

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {p : PlainArgs ChArgs} {sp0 : BitVec 64} {E : Bool → State}

theorem at7c_of_q809l {ra keyp : BitVec 64} (hE : Ctx p sp0 E ra) (R : Bool → RegFile)
    (M : Bool → Memory) (ps : Bool → PState)
    (hR : ∀ b (i : BitVec 5), 24 < i.toNat → i.toNat ≠ 29 → (R b).read i = (E b).regs.read i)
    (h19 : ∀ b, (R b).read 19 = keyp) (h20 : ∀ b, (R b).read 20 = p.arg.out)
    (h21 : ∀ b, (R b).read 21 = p.arg.inp) (h22 : ∀ b, (R b).read 22 = len64 p.arg.n)
    (h29 : ∀ b, (R b).read 29 = sp0 - 0x40#64)
    (h5 : ∀ b, ((R b).read 5).setWidth 32 = p.arg.ctr)
    (hw : ∀ b, Wrote (stackBelow p.stackLo sp0) (E b).mem (M b))
    (hsave : ∀ b, SaveOk sp0 (E b) (M b))
    (hnc : ∀ b, readBytes (M b) (sp0 - 0x4c#64) 12 = readBytes (E b).mem p.arg.nonce 12)
    (hkey : ∀ b, BufDisjoint (p.arg.out, p.arg.n) (p.arg.key, 32) →
      readBytes (M b) keyp 32 = readBytes (E b).mem p.arg.key 32)
    (hkp : keyp = p.arg.key ∨ keyp = sp0 - 0x70#64)
    (hcw : ∀ b, readLe (M b) (sp0 - 0x50#64) 4 = p.arg.ctr.toNat) :
    At7c p sp0 E (tw (fun b => { E b with sp := sp0 - 0x70#64 }) R M 0x1004c7c#64 ps) keyp := by
  sorry

end Q783
end
