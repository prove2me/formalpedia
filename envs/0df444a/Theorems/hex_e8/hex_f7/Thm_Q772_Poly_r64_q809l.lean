-- Prove2me | Theorems.hex_e8.hex_f7.Thm_Q772_Poly_r64_q809l
-- name    : Q772.Poly.r64_q809l
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:35:25.93627+00:00
-- url     : https://prove2.me/theorems/e8f78782-6edf-5d11-a3be-513dc8ab1a29
-- title:
--   Q772.Poly.r64_q809l (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.exists_polyOk` and `ChachaPolyCt.chachaOk`, carved for this platform from the Lean development *Machine-code proofs of the ChaCha20 and Poly1305 kernels (chachaOk, exists_polyOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (lockstep symbolic execution of BoringSSL's ChaCha20 scalar and NEON kernels and its Poly1305 implementation in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestones ChachaPolyCt.chachaOk and ChachaPolyCt.exists_polyOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q772.Poly`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem r64_q809l (h : (n == 31#5) = false) : (mk E V pc).readReg .W64 (.gpr n) = V.r n
--   ```
--
--   **Definitions.** The statement is written with `Q772.Poly.Vw` and `Q772.Poly.mk` (definitions bundle `Q809L000` of this split).
--
--   **Used by.** The proofs of `ChachaPolyCt.chachaOk`, `ChachaPolyCt.exists_polyOk`, `Q772.Poly.ex_cmpi_q809l`, `Q772.Poly.ex_ret_q809l`, `Q772.Poly.f_adc64_q809l`, `Q772.Poly.f_add64_q809l`, `Q772.Poly.f_lsr32_q809l`, `Q772.Poly.finTail_q809l`, `Q772.Poly.finish_ct_q809l`, `Q772.Poly.kldpW_q809l`, `Q772.Poly.kldrW_q809l`, `Q772.Poly.kstpW_q809l`, `Q772.Poly.kstr_q809l`, `Q772.Poly.mulSeg_q809l`, `Q772.Poly.s_addlsr_q809l`, `Q783.ChN.loop_q809l`, `Q783.ChN.tail_q809l`, `Q794N.epi5_q809l`, `Q794N.ex_addsi_q809l`, `Q794N.kmi_q809l`, `Q794N.loop256_q809l`, `Q794N.mid512_q809l`, `Q794N.path512_q809l` and `Q794N.setup512_q809l` of this split import it.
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

section
variable (E : State) (V : Vw) (pc pc' : BitVec 64) (d n m : BitVec 5)

theorem r64_q809l (h : (n == 31#5) = false) : (mk E V pc).readReg .W64 (.gpr n) = V.r n := by
  sorry

end

end Q772.Poly
end
