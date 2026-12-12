-- Prove2me | Theorems.hex_dc.hex_55.Thm_ForgottenOrderV2_iabs_of_nonpos
-- name    : ForgottenOrderV2.iabs_of_nonpos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:27:52.71218+00:00
-- url     : https://prove2.me/theorems/dc55cd24-ae61-5096-9f37-2e9cbfd110f3
-- title:
--   Iabs of nonpos (ARR-2026-1PT4297HNX9T4RBD)
-- statement:
--   Formalized theorem `ForgottenOrderV2.iabs_of_nonpos` from **Sharp Costs and Exact Semigroups from Forgotten Quantum Order** (`ARR-2026-1PT4297HNX9T4RBD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ForgottenOrderV2.lean` (`ARR-2026-1PT4297HNX9T4RBD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Costs and Exact Semigroups from Forgotten Quantum Order", AIRR.SCIENCE record ARR-2026-1PT4297HNX9T4RBD, https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/ — lean/ForgottenOrderV2.lean#L40-L42

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem ForgottenOrderV2.iabs_of_nonpos {x : Int} (h : x ≤ 0) : iabs x = -x := by sorry
