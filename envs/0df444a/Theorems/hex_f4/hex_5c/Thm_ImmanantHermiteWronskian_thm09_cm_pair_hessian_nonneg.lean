-- Prove2me | Theorems.hex_f4.hex_5c.Thm_ImmanantHermiteWronskian_thm09_cm_pair_hessian_nonneg
-- name    : ImmanantHermiteWronskian.thm09_cm_pair_hessian_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:32:11.452364+00:00
-- url     : https://prove2.me/theorems/f45cba21-bb71-504d-94b0-4a91bad19256
-- title:
--   Thm09 cm pair hessian nonneg: Pairwise repulsive Hessian kernel `12 * m_i * m_j * (x_i - x_j)^2 >= 0` for positive masses
-- statement:
--   Pairwise repulsive Hessian kernel `12 * m_i * m_j * (x_i - x_j)^2 >= 0` for positive masses.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantHermiteWronskian.thm09_cm_pair_hessian_nonneg` from `src/ImmanantHermiteWronskian.lean` (`ARR-2026-0XJ6EWWNAA8279GG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean#L162-L169

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem ImmanantHermiteWronskian.thm09_cm_pair_hessian_nonneg (mi mj : Nat) (xi xj : Int) :
    0 ≤ (12 : Int) * (mi : Int) * (mj : Int) * ((xi - xj) * (xi - xj)) := by sorry
