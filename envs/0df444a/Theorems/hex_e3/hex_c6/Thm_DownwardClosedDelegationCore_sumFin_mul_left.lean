-- Prove2me | Theorems.hex_e3.hex_c6.Thm_DownwardClosedDelegationCore_sumFin_mul_left
-- name    : DownwardClosedDelegationCore.sumFin_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:56:57.411329+00:00
-- url     : https://prove2.me/theorems/e3c6642a-0029-5e7b-b8c2-84ec0f3816c8
-- title:
--   Sum Fin mul left (ARR-2026-33WRPE9H2N84PR9Q)
-- statement:
--   Formalized theorem `DownwardClosedDelegationCore.sumFin_mul_left` from **Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds** (`ARR-2026-33WRPE9H2N84PR9Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DownwardClosedDelegationCore.lean` (`ARR-2026-33WRPE9H2N84PR9Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds", AIRR.SCIENCE record ARR-2026-33WRPE9H2N84PR9Q, https://airr.science/papers/ARR-2026-33WRPE9H2N84PR9Q/ (DOI: 10.5281/zenodo.24645622) â€” lean/DownwardClosedDelegationCore.lean#L200-L204

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem DownwardClosedDelegationCore.sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by sorry
