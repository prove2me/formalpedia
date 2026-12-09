-- Prove2me | Theorems.hex_dd.hex_87.Thm_DownwardClosedDelegationCore_binom_succ
-- name    : DownwardClosedDelegationCore.binom_succ
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:55:54.535283+00:00
-- url     : https://prove2.me/theorems/dd8716f3-f682-5435-a9d1-fdad4a0b3f7e
-- title:
--   Binom succ (ARR-2026-33WRPE9H2N84PR9Q)
-- statement:
--   Formalized theorem `DownwardClosedDelegationCore.binom_succ` from **Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds** (`ARR-2026-33WRPE9H2N84PR9Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DownwardClosedDelegationCore.lean` (`ARR-2026-33WRPE9H2N84PR9Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds", AIRR.SCIENCE record ARR-2026-33WRPE9H2N84PR9Q, https://airr.science/papers/ARR-2026-33WRPE9H2N84PR9Q/ (DOI: 10.5281/zenodo.24645622) â€” lean/DownwardClosedDelegationCore.lean#L31-L31

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem DownwardClosedDelegationCore.binom_succ (n k : Nat) : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := by sorry
