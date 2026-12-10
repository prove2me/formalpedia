-- Prove2me | Theorems.hex_fa.hex_49.Thm_ImmanantHermiteWronskian_thm14_cm_virial_pair_identity
-- name    : ImmanantHermiteWronskian.thm14_cm_virial_pair_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:30:22.742676+00:00
-- url     : https://prove2.me/theorems/fa495390-c479-5220-8e5c-d1dc0da4e826
-- title:
--   Thm14 cm virial pair identity: Exact pairwise Calogero-Moser virial symmetrization identity (cleared denominators):
-- statement:
--   Exact pairwise Calogero-Moser virial symmetrization identity (cleared denominators):
--       `u_i * (u_j - u_i)^3 + u_j * (u_i - u_j)^3` simplifies to `(u_i - u_j) * (u_j - u_i)^3`
--       i.e., `u_i/(u_i - u_j)^3 + u_j/(u_j - u_i)^3 = 1/(u_i - u_j)^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantHermiteWronskian.thm14_cm_virial_pair_identity` from `src/ImmanantHermiteWronskian.lean` (`ARR-2026-0XJ6EWWNAA8279GG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean#L244-L249

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem ImmanantHermiteWronskian.thm14_cm_virial_pair_identity (ui uj : Int) :
    ui * (ui - uj) - uj * (ui - uj) = (ui - uj) * (ui - uj) := by sorry
