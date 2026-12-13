-- Prove2me | Theorems.hex_fd.hex_c3.Thm_Q772_Poly_kldpW_q809l
-- name    : Q772.Poly.kldpW_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:34:57.152998+00:00
-- url     : https://prove2.me/theorems/fdc38bc5-0db1-5665-a94e-1084d71533f6
-- title:
--   Q772.Poly.kldpW_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q772.Poly`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem kldpW_q809l {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
--       (pcv pc' : BitVec 64) (o : Nat) (d1 d2 n : BitVec 5) (off ea : BitVec 64)
--       (v1 v2 : Bool → BitVec 32)
--       (hdec : decode (word o) = some (.ldp .W32 false (.gpr d1) (.gpr d2) (.Offset (.gpr n) off)))
--       (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
--       (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false) (hn : (n == 31#5) = false)
--       (hea : ∀ b, (V b).r n + off = ea)
--       (hr1 : ∀ b, (V b).m.canRead ea 4 = true) (hr2 : ∀ b, (V b).m.canRead (ea + 4#64) 4 = true)
--       (hv1 : ∀ b, (V b).m.read32 ea = v1 b) (hv2 : ∀ b, (V b).m.read32 (ea + 4#64) = v2 b)
--       (h : Reach k s₀ (fun b => mk (E b)
--         (setR (setR (V b) d1 (zx (v1 b))) d2 (zx (v2 b))) pc') Q)
--       (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
--       (hpc : pc' = pcv + 4#64 := by decide)
--       (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
--       Reach k s₀ (fun b => mk (E b) (V b) pcv) Q
--   ```
--
--   **Definitions.** The statement is written with `Q772.Code`, `Q772.Reach`, `Q772.word`, `Q772.Poly.Run`, `Q772.Poly.Vw`, `Q772.Poly.mk`, `Q772.Poly.setR` and `Q772.Poly.zx` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyCt.exists_polyOk`, `Q772.Poly.finTail_q809l`, `Q772.Poly.finish_ct_q809l` and `Q772.Poly.mulSeg_q809l` of this split import it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Std.Tactic.BVDecide
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem kldpW_q809l {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (d1 d2 n : BitVec 5) (off ea : BitVec 64)
    (v1 v2 : Bool → BitVec 32)
    (hdec : decode (word o) = some (.ldp .W32 false (.gpr d1) (.gpr d2) (.Offset (.gpr n) off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false) (hn : (n == 31#5) = false)
    (hea : ∀ b, (V b).r n + off = ea)
    (hr1 : ∀ b, (V b).m.canRead ea 4 = true) (hr2 : ∀ b, (V b).m.canRead (ea + 4#64) 4 = true)
    (hv1 : ∀ b, (V b).m.read32 ea = v1 b) (hv2 : ∀ b, (V b).m.read32 (ea + 4#64) = v2 b)
    (h : Reach k s₀ (fun b => mk (E b)
      (setR (setR (V b) d1 (zx (v1 b))) d2 (zx (v2 b))) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  sorry

end Q772.Poly
end
