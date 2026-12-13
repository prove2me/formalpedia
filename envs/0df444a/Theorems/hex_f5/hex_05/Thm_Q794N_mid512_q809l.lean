-- Prove2me | Theorems.hex_f5.hex_05.Thm_Q794N_mid512_q809l
-- name    : Q794N.mid512_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:40:02.753326+00:00
-- url     : https://prove2.me/theorems/f50529cf-b4ab-56bc-9491-42dacd6eeaca
-- title:
--   Q794N.mid512_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q794N`, with `open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN`):
--
--   ```lean
--   theorem mid512_q809l (X : Cx E F lo out inp n) (raN : RaOutN E) (hlo : lo.toNat + 128 ≤ F.toNat)
--       (key nonce P : Bool → List (BitVec 8)) (ctr : BitVec 32) (i : Nat) (V : Bool → Vw)
--       (hV : ∀ b, A5 (E b) F lo out inp n (key b) (nonce b) (P b) ctr i i 5 (V b))
--       (cont : ∀ W : Bool → Vw, (∀ b, B5 (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (i + 1) 5 (W b)) →
--         Reach k E (fun b => mk (E b) (W b) 0x100a2a4#64) Q) :
--       Reach k E (fun b => mk (E b) (V b) 0x100a1b4#64) Q
--   ```
--
--   **Definitions.** The statement is written with `Q772.Reach`, `Q794N.A5`, `Q794N.B5`, `Q794N.RaOutN`, `Q772.Poly.Vw`, `Q772.Poly.mk` and `Q783.ChN.Cx` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proof of `Q794N.path512_q809l` of this split imports it.
-- source:
--   the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

set_option maxHeartbeats 8000000 in
theorem mid512_q809l (X : Cx E F lo out inp n) (raN : RaOutN E) (hlo : lo.toNat + 128 ≤ F.toNat)
    (key nonce P : Bool → List (BitVec 8)) (ctr : BitVec 32) (i : Nat) (V : Bool → Vw)
    (hV : ∀ b, A5 (E b) F lo out inp n (key b) (nonce b) (P b) ctr i i 5 (V b))
    (cont : ∀ W : Bool → Vw, (∀ b, B5 (E b) F lo out inp n (key b) (nonce b) (P b) ctr i (i + 1) 5 (W b)) →
      Reach k E (fun b => mk (E b) (W b) 0x100a2a4#64) Q) :
    Reach k E (fun b => mk (E b) (V b) 0x100a1b4#64) Q := by
  sorry

end

end Q794N
end
