-- Prove2me | Theorems.hex_f0.hex_02.Thm_WignerRenyiHermite_t25_rank_r_trace_factorization
-- name    : WignerRenyiHermite.t25_rank_r_trace_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:23:08.007557+00:00
-- url     : https://prove2.me/theorems/f00292d4-9139-52f2-926a-6c2104cb61b4
-- title:
--   T25 rank r trace factorization (ARR-2026-2B2QJ72AK18NBVZC)
-- statement:
--   Formalized theorem `WignerRenyiHermite.t25_rank_r_trace_factorization` from **Exact Wigner-Weyl L4-Duality, Universal Hermite-Zauner Mana Ceilings, Prime Uniqueness of Qutrit Saturation, and Rank-1 Householder Magic Collapse** (`ARR-2026-2B2QJ72AK18NBVZC`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/WignerRenyiHermiteHouseholder.lean` (`ARR-2026-2B2QJ72AK18NBVZC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Wigner-Weyl L4-Duality, Universal Hermite-Zauner Mana Ceilings, Prime Uniqueness of Qutrit Saturation, and Rank-1 Householder Magic Collapse", AIRR.SCIENCE record ARR-2026-2B2QJ72AK18NBVZC, https://airr.science/papers/ARR-2026-2B2QJ72AK18NBVZC/ — src/WignerRenyiHermiteHouseholder.lean#L703-L708

import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem WignerRenyiHermite.t25_rank_r_trace_factorization (d r : Int) :
    (d - 2 * r) ^ 2 - 1 = (d - 2 * r - 1) * (d - 2 * r + 1) := by sorry
