-- Prove2me | Theorems.hex_e3.hex_8c.Thm_FermionicKyFanMultigraph_cubic_sign_at_minus_half_r
-- name    : FermionicKyFanMultigraph.cubic_sign_at_minus_half_r
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:37:03.087725+00:00
-- url     : https://prove2.me/theorems/e38c34e9-f56a-5752-abe8-82c42d668a8e
-- title:
--   Cubic sign at minus half r: Exact IVT root-bracketing sign for C_Q at lam = -r/2 (cleared factor):
-- statement:
--   Exact IVT root-bracketing sign for C_Q at lam = -r/2 (cleared factor):
--       5*a*r^2 - 2*a*r + a - 4*r^2 + 4*r > 0 for all r >= 2, a >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FermionicKyFanMultigraph.cubic_sign_at_minus_half_r` from `lean/FermionicKyFanMultigraph.lean` (`ARR-2026-48EN6YYJ0D9178DD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, and Infinite-Family Breakdown of Quasi-Com", AIRR.SCIENCE record ARR-2026-48EN6YYJ0D9178DD, https://airr.science/papers/ARR-2026-48EN6YYJ0D9178DD/ — lean/FermionicKyFanMultigraph.lean#L208-L218

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem FermionicKyFanMultigraph.cubic_sign_at_minus_half_r (r a : Int) (hr : 2 ≤ r) (ha : 1 ≤ a) :
    0 < 5 * a * r * r - 2 * a * r + a - 4 * r * r + 4 * r := by sorry
