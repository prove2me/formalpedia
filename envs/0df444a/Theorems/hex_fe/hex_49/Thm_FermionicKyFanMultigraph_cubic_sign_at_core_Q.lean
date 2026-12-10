-- Prove2me | Theorems.hex_fe.hex_49.Thm_FermionicKyFanMultigraph_cubic_sign_at_core_Q
-- name    : FermionicKyFanMultigraph.cubic_sign_at_core_Q
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:36:21.678747+00:00
-- url     : https://prove2.me/theorems/fe4908ad-f457-59b1-94f9-f4f5295204dc
-- title:
--   Cubic sign at core Q: Exact value C_Q(r, a, lam_core_Q) < 0 (cleared by 2, with z = 2*lam_core_Q = r*(r*a + r - 1)):
-- statement:
--   Exact value C_Q(r, a, lam_core_Q) < 0 (cleared by 2, with z = 2*lam_core_Q = r*(r*a + r - 1)):
--       2 * C_Q(r, a, z/2) = - 2 * r^4 * (2*a*r - r + 1)^2 < 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FermionicKyFanMultigraph.cubic_sign_at_core_Q` from `lean/FermionicKyFanMultigraph.lean` (`ARR-2026-48EN6YYJ0D9178DD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Fermionic and r-Fold Degenerate Ky Fan k-Negativity: Exact Looped Multigraph Reduction, Parity Coincidence Dichotomy, and Infinite-Family Breakdown of Quasi-Com", AIRR.SCIENCE record ARR-2026-48EN6YYJ0D9178DD, https://airr.science/papers/ARR-2026-48EN6YYJ0D9178DD/ — lean/FermionicKyFanMultigraph.lean#L220-L230

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD

open FermionicKyFanMultigraph

theorem FermionicKyFanMultigraph.cubic_sign_at_core_Q (r a : Int) :
    let z := r * (r * a + r - 1)
    8 * z * z * z
    - 8 * (a * r * r + r * r - 2 * r) * z * z
    + (6 * r * r * r * r - 12 * r * r * r + 6 * r * r - 8 * a * r * r * r * r - 8 * a * r * r * r) * z
    + 2 * (5 * a * r * r * r * r * r * r - 6 * a * r * r * r * r * r + a * r * r * r * r
           - 4 * r * r * r * r * r * r + 7 * r * r * r * r * r - 2 * r * r * r * r - r * r * r)
    = - 2 * (r * r * r * r) * (2 * a * r - r + 1) * (2 * a * r - r + 1) := by sorry
