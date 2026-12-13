-- Prove2me | Theorems.hex_ee.hex_27.Thm_Q770_Inv_write64_q807s
-- name    : Q770.Inv.write64_q807s
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T18:44:12.078976+00:00
-- url     : https://prove2.me/theorems/ee27906a-f46b-529c-bc74-d88a94fb2484
-- title:
--   Q770.Inv.write64_q807s (intermediate lemma)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ChachaPolyCt.startOk_and_exitOk`, carved for this platform from the Lean development *Machine-code proof of startup and exit (M5, startOk_and_exitOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model). The statement and its proof are that development's. It formalizes the milestone ChachaPolyCt.startOk_and_exitOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `Q770`, with `open Arm64 ChachaPolyCt`):
--
--   ```lean
--   theorem Inv.write64_q807s {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m)
--       (hF : ∀ a, F a → IsRw m₀ a) (a : BitVec 64) (v : BitVec 64)
--       (ha : ∀ i, i < 8 → F (a + BitVec.ofNat 64 i)) :
--       Inv F m₀ (m.write64 a v)
--   ```
--
--   **Definitions.** The statement is written with `Q770.Inv` (definitions bundle `Q807S000` of this split).
--
--   **Used by.** The proofs of `Q770.exit_run_q807s` and `Q770.startup_q807s` of this split import it.
-- source:
--   the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proof of startup and exit (M5, startOk_and_exitOk) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; after the milestone ChachaPolyCt.startOk_and_exitOk of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64

import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys
import Definitions.hex_f2.hex_32.Def_Q807S000

section

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

theorem Inv.write64_q807s {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m)
    (hF : ∀ a, F a → IsRw m₀ a) (a : BitVec 64) (v : BitVec 64)
    (ha : ∀ i, i < 8 → F (a + BitVec.ofNat 64 i)) :
    Inv F m₀ (m.write64 a v) := by
  sorry

end Q770
end
